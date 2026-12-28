import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0xe21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17def42a6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1696cb594)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5d03a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2844f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1736df2a0)) (leaf 0x1722dc4b837)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762744d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba572)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x101163) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16eed629e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe15c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 54 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x165ec4586)) (leaf 0x1622bc48831)) (.fork (leaf 0xc21742a84d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x5)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x104a07) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x109147) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x180efa2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1d62b45588b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x164ec2582)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x176ee62a2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1151d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b617c2d81b) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10e1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x185703604)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x150870)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1686c9590)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x117197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa3144a855)) (.fork (leaf 0x105175) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17aeee2a4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21e434867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a432849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x154878)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x19623445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1646c1580)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x20220438841) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xced96242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x151872)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842e859) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x107131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x184f02602)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1151d1)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x108139) (leaf 0x1d2394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x167ec829a)) (leaf 0x1822c456891)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bb)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1161e9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x179eec2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10616f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1161f7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 52 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 57 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1606b9296)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10a17b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x181efc2a8)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16ced229c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1656c3584)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1776e72a2)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xda1341680d)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x121892))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1726dd2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 55 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x168eca592)) (leaf 0x10e1b1)) (.fork (leaf 0xc217c2d857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1181c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1538f6)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 52 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14e86c)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1646c1298)) (leaf 0x1622bc56891)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x20220438861) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1da2f4588ad) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61bc3686b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x184f022aa)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10e1d1)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16f6d729e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5582b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101e9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x85)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xba16c2981b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10617b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1816fb2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16c6d129c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xbe16c2781f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc558a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 53 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1656c3298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x176ee65ca)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1161ed)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15687c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1508f0)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1151c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x63e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(finish h)⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x102a03) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16b6cf29c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11b806))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1762b45582b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a452889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1766e55c8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844e821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b44682d) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 56 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3b83f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1857032aa)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x128820))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1706d929e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239462865)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1686c929a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10d1c7)) (.fork (leaf 0xe21b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bd)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x108a0f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x120890))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15587a)) (leaf 0x1822e45a839)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14f8ee)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde19c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5588b) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x165ec4298)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d22c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1776e75cc)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043e879) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x172ede2a0)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1696cb29a)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5b036)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17d6f32a6)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0xe21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26b45188a16858b26d409f42c382f2179213ec27d17810afe194832302790af65e384a9096201a4274814085270cd414942bb82b21dcc3b642b9967e2c9215bc79510210ad60ac87730f821db2159c27d184e09da158c3f107da0502157c009170e2c045ad8baa855b2cd45a882a6855725dc64c897a85532cfc5a183c2854f2cac6558b26854b257c57b8972854311c42d1429793a20a5a14dc3a3074a04f214bc9d502850a5655b881485270cb409e428b8f2a1db213fc81b190a2052138cbbf0b9a026c119426f9332267409f426d87420e7c09e426b977e08f460b823884d30e441c6813c84cf0dac1b8814084cb42ac85d41e383c63b5a131c1e31da909860f18ed284bf078c768425d83c63b3a0bec17d1bc9096e0be8de284af05f46f0425582fa377a129c17d1bb9060e0c18dd684a3060c6ea424f8306374a122c1831ba108fe0c18dce830f061c6dc4237830e36da118c1871b6908be0c38db2845b061c6d8422b801636a2114c1bb1aa5089e0dd8d50842b06ec6a7421383763532108c1891a61063e0c78d20841f063c68f41918322344a0edc1911a21061668181db030a33d2106c1db19e108265db8934840f2edc35a41539762054a102c2e912222f1a100c9ad146228320fec81b18ca20620fdc39b027907b63c7881883d7207c3bd87f883d3055434989a30d0d079e77589331dd9078e76580011d9906f66dd87831b7906965c68aca804f2f0c1a5802706a5066e5dd87f918be1fda0c6cd291a56062e34e8bbc81431ac40508bbe830f36b40ac8dae8307372c6e6816f8f361e745df816f179106066dd8c111b7905fe6f38de9034a1ef45dd417d9bb205cc6ed40cf9b32365c6058d6c8017002c6c98d808017078c06781bb1aaa06e46a3819b1a6e063c693818102fe060c0c3818b02fa002c85c90b7196d002e0058cc482fb05f4669418b831633720c3c18719d5060e0c18cfa82ff05fc6854181831a3462067c1bb037206240c781911ad235ac6ac8d531a86351469d8d331a42344c0de8185030233cc67a8cef19c6033c67041bd9a0633fc0de41e3837606e40c48d7d1afe35b40f08d651aa635146988d2917ea34aa0f0cd6d1aae300c6ac41db83b6337c0a68ce083b7060467141bd8e5a2ee20ddcd4902e2352a0dcc189033634d20c4c1b9037606240c281811a0a341c67f8cf319ea33bc67180cd19c106ee0c88d148373063c691419b833606440c68d168337063c69241919a1a000c687418f9a36055468e418d82fe0624684417f830605fc67c4183830e060c67441878316061c66d418b8316063485b90b5196906360058cc2831705f4668418982fe061467b417f830605fc6734183830e060c66c4187830e062485a90b3196506260058cc0830f05f4667418582fe0604672417f830605fc66b41838306061485990b1196106160058cbe830705f4666418182fe33540c08183215e42b46564183801632ea0c0c17d199105fe0bf8181216242bc6574181801632f20bfcccb02fb2ed4663400b976232e2004c00918ba002a0bdc00918b6002a0bcc00918b2002a0bbc00918ae002a0bac009189a002a003c009185a002a002c00517ca001a0b9c00517c6001a0b8c00517c2001a001c00517be001a000c00117ba000a0acc00117b6000a0aac00117b2000a0a6c00117ae000a0a1cbb717662f420a0cbb517622f3a09fcbb3176e2f3209ecbb1176a2f2a09dc00b175e002209ccba5001504de5d1800a82632de4005412b962e002a094cb110015049e587800a824b2914005412392a2001a090c94f000d047e4a58006823b251c003411b928a001a08cc943000d045e4a08006822b24fc00341139206000a088c9010005043e47e8002821b1ec4003410b8f5e001a084c7ad000d041e3d48006820b1e9c00341038f4a001a080c7a3000d03fe3d0800681fb1e7c00340fb8ed6000a07bc6c9000d03d6363800681df1b1400340ed8d86001a075c6c1000d03a635f800681cf1af400340e58d76001a071c681000d036633f800681af19ec00340d58cf2001a069c675000d03463398006819f190400140cd8c7e000a060c0070c7a001205fc0070c76001205ec0070c72001205dc0070c6e001205cc0070c6a001205bc0070c66001205ac0030c620002059c0030c5e0002058c0030c5a0002057c0030c560002056c0030c520002055c0030c4e0002054c0090c42002a053c0090c3e002a052c0090c3a002a051c6170011027e30a8008813b183c00440998bba002204bc45f0011024e18e800481230c6c002408d86320012045c315000902261878004810f0c34002408585a20002040c2cd000101de165800080eb0b240004073858a0002038c2c3000101be15a800880db063c002406b831a0012034c1890009019e0c3800480cb0614002406383060012030c17f0009017e0be800480bb04e4000405b816a001202cc0b10009015e057800480ab02a40024053814e0012027c0a5000901360518004809301dc000404780e60002021c071000101060368004805301ac002402780ce0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8e611c8bbe846b08d45df4007800e0b0211dc23b177d16761a98bc286a30d445e1434d869a2f0a2cdca6b178d16563fc8bba8b271fcc5dd459194da2f1a2c6c17b174d162e0048baa8b0b229c5e0458190962ef213cc279178109ee13d8bc085670acc5e0457f8e822ee22bec1550d0d15ee3a28bb88af31cec5dc45778e862ee22bac73d177115ce4548bc08ad71cfc5dc4569913e2f022b0c0090c3508c60ac821b0eda1e4c5df403d807a2f0a0c8c231032236846cb8d990ea22ee22accd570de235620c8c1911b010cfe5e088a1191e22920e5c1cb17750cee19d833f027915365e485d5179205b40f045439c36209c70e453f88f604f229ac0090bea186a0f6c81f03d914be13f80ff1046050a261c4c31a0106460c88d8a860b0c1483c4527860a41da0c6c18d1a59127624e8d3c8a3b2f0c01c804106990cce197833315fe2b2a28acbbd1102213a287ce71110a39ca284cbbd17aa1344441884e81172f0c1a5808b0699141e418820b0286141600281408a073ac414f8eae8a0339fc7408e711ce639946148e5c89ff21bc5df434f869e2f0a27bc8db113d13d6376889e89e30bfc27044ef97860d4c5f4834e89c70b945e244db977e08ec11984df00a60fd226acbc50562134e5e28383084e0f2a268cb39166a2f52267cbc7167e2d0c5e282e509510bbe1778bd5166a2ca2266caff07ee2b2a264cbc705ca16b425444c78ace066429944c58f821f2409f429f91be2f0414f8bbf11d22ee2205cbc1050a0e7213acbc1050a09d411bc223044204f2115c7991021089e5e384770a7612a2108c4db179107862b6840a8377053432341b98faa1f3409f4189977a214c640884e830f2efc3c8887f10e5060e4d1899f027d06061f783eb17a505f65088ca31419002e0c0823702fa060c0c78dc9030e089c108800b031206e40dd8da91b5607841158d591b321bdc695422b9a6235141158d591b3234ec38f8bb88457354c6a08d511ace35e46c08d8e842308446b0822b019e35d2113c22b019e089c6bc8d91001636aa11bc17f1be506067038e05046e37d40c08df6846f063c6e2825104b608560bf8df0831f08dc10a81911b22063c1138d7a842b369c0c88d8b1b0106460c78d771aea07840c28d5c831f06141088d62830b085426284c7031e06442618184898f063469744c5893a34fa261ccfd0cda33fa260cebd000e3afa25fcef9000a3bea25ecf0712ca3c2225dcbb91f9229047e544b9978612ec25c8bc720862b9c82244bb9776410c2a890448973410c1d89044860b0c14839840520e10c161828bc6896f426c0bd909c8453428c00490a4844f08446b38229093a06e46a14211844e12dc0c68210896f12746a0417f9bce05fc5e087dd1bd1079e77681e717920c04775423384662efa25ac2c5027e255450644af978e11bc15e44ab977a2cf4250c7811095127e1628b22893b34e40508d3a8937050c0b8814089272cf4595449185ee0cec16a448f8ca21fea235c78f102d118e000832b08c511a64c58bd488cf25cc4be866108ca050c4c18bd488cb2604229446385b60b52230cad1193e2b3222fc69510a911764288bbc88ab2aa45474453930e050a228cadd159d1136368864d0c8d112e521893a888f05bc050886904650dfe1bf8bc288832efc5dc86a30e7a03d443a40f7856e04fa071c81501fe038c0a140eb977203ac07b873c886321245de40ff902203fc40a442f87020ddc0a0442b91c61e4c4084425977e08ec11980950282091c1208bd288232f0c01c83810699103e7388e7311322ef20fdc39703f508f611e8bbe881b2b346488ad288170bfc26b44099776068c2a081cc880f2f1c0028aad0a1d041607e8105102510165a68bbc88072ee439f80e708031d2c0a143ff97860d4c0138bc7096212a4049806902810ff6044814087f714dc29f8bd287f305ac11943f792ae257409f43f589d213ac0a043db8186031c09e43d9891a122c09e40e797721cfc073873a87af099c1a643d5937a2f121e9c5ad08ee168a1deca65178d0ee656e8ae1178e0b941a543b3a03e2a6c81043b18a9a2f0a1d7c19505650bd65e482f509d20eb62708c1509b50b164db82c4875741ec2ec907c860b41c4839830516822f121d4c81918c2205a187cbc9124a0c3c54e8aa317a90c5e51d8316874f388471b43a58e9a1d3c18a43a3977e238c35482fc85df2d54177439d84ea2f021c8ca8919322a3218bc8eb062d0dd637c86ff0e7d05de82c817720b50da6612827486cf3e3c1f98f90805b00b45e140a181422ee21b2cf611eed0d7e7eb81751fb10d1e57f8ad4863b420418e434590f22efa19bc92502850c7e65582e882f305e4846431d82f2422a184c30917890c6e54a8a9317a90c663da879505750c5e5c38baa862b2d6c5a88bd485db238c46d88ed05da2efa189ca8b17910c463a08c610e850c3e5458bc8861b290433582f085fb0bf45df430b8d9e1a1a184c3c718660f22183d01f09da4082182d0710b6a41ca0bcd08502f2421a181c79915090bc61788bb885fb2d8c3cc886e85e72e145d542f18e7631c439e42ef96be2f52176cbc1043609ca175c7bb15a90ba636a8a3914210b5e4608bbc85a703d4083814285a320446448812859f1c546388712859b24cc5e442cb925225ca13bc277178109ce1398bc08593137461c84de858f)) (q (ReplayFast.packedGroup 6 0x1d2438c46cf8b36047c1de46cd8efe1882365c6a311020d14643861c8d9317342ec8b228d8f2a5c54c81428d8b2cf4592423d977e08ec5fe823c8d87101459246c1921618f229fc4790a7d1afe16c85e2832f00bc064819700551af617d85e28d77053c0e8421f843e087409e46b9978600cc35846b785ba178a35ac1f103ea0ac2244c489090e04f20e4c1c91832072a359c1f103ea0502358cbc305ca152c1a546a788fe16d62d685a2875b0eb45e44405880a16d45e346a196762c9234ec4850d0d0d0e1a0834302791a4649486188d1b2f0c5118437178908161028bc28d133e747cf83671f063d947b745c19792139c2e084e08d0f2f242ea816b0c511a167fc900e84bf3fa47df825e8c8b3e547d4463f9ed63e12304cf6b1efd176e7a18f588a073c6479644c19e323cca25ec4c10979135e73b8e8c895312a473044c39c96398225fce4b1ccd094e1298e3682ff05fc70944b99bf6384a12ec17f1c1909166fd8e0c841f079c2818f4483cf079c25f8f2e83cf079c107824504ba3b820f3c1e71e35083e25c820f0c7e3a9225cc4b709ae3a3a25bc4b7098639e225bc4a90972398a254c4a9096e3932254c253095238e2129c23f04a6388a11fc17f047e383a0bfc22d02fe37f203cc155018601fc10c807888af021422b449b870226144c783770935141e41682030a0d0c2e4d9868f02aa1aac18545b991ea1ae2288cb9f127112765ce891888b72e744c9445988b61162234c5db0b710c163048510830b061432241db830a361c0ed849d1b3d08b60c2822d08d236220bbc1770609190632083048d07406c8184681a03a40ba33fd01b205d19f67f890068cf73fc480246799f6a098a33bcf8d1f4119d67c58fa08ce73cec7a746719e763d42337c2571e49078e74c81e28cbb3a6c0f146579cde3a0a32ace6f1d09193e7208e568017002c7174647801638b2322cd870459061632281851abd19166ad8d7284534244114425ba11e08a2128d091212d08568479096831f063c70b420d831e3852005c18f001638620c8c20d1bfd063e322821504b609440c8818f1b8d19161068e028c8708347004229a12608a20bcd08302f10c1683683048a4f41a42934177a08205da320d03f02ed119e81e8466897740ec23342639f8e098a130cfc504c10d7e7e1835f09763f421afc35f1fbd140e79584bf83ce3c5a12bcee904ad09567738254849f3b8c12744bd9dbe09120f3c25d097a12fc76e81e71ddd12fe25f8efc897b12f478541e39d5a078a117ceab045d084e753821289833a8c107425d8c7e09742608ea10a063aca260c4c11d8118fe74584d79cea130e72f84b99c9212de71a84a99c3e094e705823f82fe37e2116cd9d03b505fe24e817f04a608fc6df8d9b045905fe0bf8dea893b3614234cd5b1add0636677818c84cb33b40c6422984ca08a425b90a0845308a4854426584ca11a425b909e88d308a4853417782ee415c25c904c82ef05dc831446788ce415425c904a88cf05dc830426384c612ec7ea426386be3f8a130c26109763f4a130c35f1fc1097e12f84bb1f9d097e1af8fdc84af095c12f81e71ded097e25f8f0484af12f4789425584aa095c0f38ef484af12fc7814255897a3c42127c24f04aa079c7794255897e3c02127c4bd1e1d0916122824f03ce3bc2127c4bf1dfd091625e8f0c83c7078c12285031d7509162608ec8845f098c11785031d7108be2608ec68427098410985031d6d084e2608ec4841f097c10785031d69083e2608ec2841b083412b81911b86093a106c17f1bdd076e0ed8255048a08bc6e041db82fe37b20c6c213093a063410781db041a130a226c78717790ff63bb82c0810b29045dc407380ea2f1c0ac8bc900e6021425484d70ef205bc3b6435390fa2204441887f08ce24940a1866112ee119423442d580022f0c1a9802707fa0b520d5c4c507ee04fc333844c828b05640d58167028911565e4892508a918f600089551256241227acbc10346102a235c81f08d505ee0bd8b7d174d138e5e088db09e912c659e8bc716862cfc27184b089e32f242e484f089230004248447582b211d40a58144891f2eec411848e899f2cf4267463b829a113231cc155013601e231bc00105b611cc16a42f382aa01fc1c4807880130024179431780120c5a1bac37517710c361868bb883d707ac5dd4635967a2c92145c159051518ce6cc87511b2d18c61f18c3907c918be02b804d07c118b65078c79142d18ae4758009160e28fc5d5462989ae2f22313c877177d18964398bbe8c47213c5de4621909a2ef230fc8531779187643a8bbe8c371fec5dd43c387862f1230cc0011209185e5338bc68c2b2a3c5e4461395122f22308c00512a5183e5428bc88c0f2a345e4460382f6184a2f9c8a5178117c64508bc08bd705c436645e793862f122f2c9bf17890abe51b82ae8bc7000416a42078142081a2f0c9c11789177e00186828bbb12a45e3446d82b205121e0c3c117890f161e28bc4878f0f1c5e243cb87962f120bac17508d90f261e48bc48ba305cc3d945c582aa01e21a5c34b178500ae0a6802a86930d245e14321800a0c822dec4b1178d129e2538bc6895b12b45e345af89b22f22270c4e11791137e26f8bc889bb13745e441d383a62eea0e6c1cd177507260e48bba839f073c5dd41d183a22eea160c1590ed9) (q (ReplayFast.packedGroup 6 0x3f94433825e86bf219c1af41bd837a190a25ec7870979093e3c3824e84ab1e1c12a420d8f0e19ba0c8c1bd041906360de819082ff06340de817e831f06f40c741e7837a1e1c0c681e6895306f40c684a8841f06340de8787041e3d6212ec18d037a097225bc18d037a12dc7464253837a0634129423f837a063411f422d837a063411640cf837a0634067464f8016193a320c2650c8105de132817688cf099423344bb84ca12ea33ecfe50cf919ee7f2867a84c3219c130426390ce3edc13148bd9fca3fb245dcfe51fdd22e60b5846c916f1b9c4db8a0c860322d418048b1835206b409e44f789ee2f02456cbc104f6302413e46d18da21f540dd48a9836a06dc09e44cd8fae1332453c5011c8a393a452cad715b62f52451cbb90176197c2014893912e224c0a148a19792050c3638925062505d6437817517a5227e5dd82850346072a180c8db0fa222aa166c301059922765e2838305620c2244dcf3d09363cfa1eaca2107a922665e180310dc122463358b0512e5222e14f88e3047122265e18371006e0d42443c32b066204f2313cbbf16c61e643134883971e1b8a43ecbc508520c2243ccd990ea2365a3edcbc51ece0d9c3ed48778d8e166a43acbc1035e21ce14c827a90e306340de823f0a860e9a437c36d06de2f4a32cca311431192e32c864b037521b60bc8527063a2192435c8810d461892430ca9b09fa2f22323c44307060f72005c1bd0c8e21ac704886910c2002a435c20d001521a63e58df4837b36ec4348dbb1b7a21ac0de8bbc90d705445dd4869978e11346de426595fe413a0c6c869031a194c132486997762f0c132803f03191e1e3c38bc290cf3eec21b8fb890cb426411448618322063a42fc6e70d5215f242ec1a310b715742994859947220ca42bc5431bed18b65e482ff0aba18a2022cb8d0c5900b6022802d005507860f08bc890ab2abc556814290a706bc0d88acc8d7707c435d4851887a108a427c68d085218b238fc7cf0e3e0502426cb63165d212e09f81b910931bac33281ba8adf15bc2af8ad28ff71fec30348478852108a422c6e70dd604fa3b5cb8b0ed5210e09f8797056921065c68b2e907f062c34d83c8821b2f1c5de877f0c42043430b471798ce1c5a30ecbbf0d46187241ec6a90ead20ee3a6874f17a920de5dc87490d4615ea1eac69b07a920a65e48af716c6249430a812112f91b364148c670d9920d65dc81430cc2100a419caff0cd606e4372457f97721d24351857e9057157c299400996be00223cfc44315fe1e7a366cbbd10fe1b32414cbbd10fe1dfc22e482787622f1a412c74d117e1c72410caff0cd625ca3c4c1a117751dc609f81b90f121dc240dcbc1118e230413b81951775041e2c081070c45203e17c85e2886f203c21b8bc2901f28a45e24713806600aa06bc0d901ae1c4a406cbb90d5e0bc2403c81f0f1e204a402c101102520061fa82c880f7023c03d47fb8236183a2d2c5a50b451fe63aa875317a9178607285e083fb207c3c681fc8fef2efc5b187288feb172c2d1418581ca1fd40c2478597820a643c247f581d203d42ba40ed9792175407643cf903e050a1e6c82110290eb61e783cd07591fce198832b0f5d1fb648386188f7b0e041a440ed86021ef2072c0ed01ca15d23f4d013204d1f9e5e4816309d60b223efc5470fb90b0e3b485b105851f762d986028fb73dbc0edcf831f3106165de862118fa188a067c185019e076a3eccb3d17791f4e04186b28f9f2f1404183f106111f2e70d81f91c391f1e5dd81410d6600d439147c58ed216f23e1c78f0c0e042c40c47bf9792084461b84de8f7b1da410847a384561e643d147b39c3620c470e47b19c8e393a004cafb00111ebe10b821902791eb64bb8c9712f11eae5e08285032a09da3d4ce1b105a38723b6cbc920160c1c33f901720561db23b4c4e70ed11e9e144828317a51e963cc8af904561e8e06888188f4302841ee479f810a25dc3cec66b1771178607585e08e532efc43f87288f370b0409f4771827e1dc416045c59f0e3e7203dc07b0b891e2e05d80b701a6038a3c3ced9040a3b6a3c2c1af04e51de62c980d50b291dbe56c8adf17a91db632084bb02f2149c10a831d04b51dae57e858a8ed313945e947679102050a3b2c16f0c511d8e44085ea8ec30a8c5e9475f8f6a1ee409f475d9c9e39923adc66315fe25da30ec8810c391d665dc8a3d17721abc33585788eaf1a3c2be4745978209cc60d82788e872efc3c6887f0c4d1d0608681030c4d1cfe2bd8c6f0ad515562aa85328e7b1eec3eb840b17751cee5e0828305220aca392c8b90e4910165a7840517891ce606c80d70e2d1cce2c080ef08b91cc64c6898917a91b2e3a486950e310b9e5e3854117761e04573859a81931b2c5df40c5818a032409e4205840a0b9c5e2472f943a289418d445388a6224c44b872e88a7223c44b88991126114c5ea472f9316050a396cbc30a8200ec1a5472b8b92175c59147298f22189a393c8b30e4b1edc45546c38b5a1b0a391cbbb039a303c0e9471f978a0b8c1f683ca8e132eec04586b303991be60da81b703f51bde35187490e8d1bd63e787cb027d1bce0cf813c8ddf02842bc46e995e6209440a439187222f22372c97312ee045c071427f84fe209441083148dc71f4457f8aca8dc30d3461883508db705cc15846978d2e) (ReplayFast.packedGroup 6 0x208c40a4a2d879e1e040cd4a2b97261c9a514c06309c1289e5e382270a761aae03485bc8af31aac2bc4775815a02c43da87750f261e6a489cbc902da244a50fc63b1645285e20285ad16550ec61d88551178e2b745dd458597822e3c2c247879d3e231c74e418f8f0e063c4d28e10831f063c71449a59c3638746118e0887173d547a9838b134a2f12509cbbd167a16022c1c4050b062caa500cad3191a2b2a4ffcbc903c215b417f8c4f0b5d27f65e1842705ca009a4eacbbd167e23044ea49fb846e26cc23649f19bee12e45dd8e251c4e1f2c704824493db2f04065828506d124ce14f879d10290da65e0836904ed060e0c189328b172da42c549eb96c62cf442049e996e2172430749e78de20b1450649e183722042115c66b0455272e57f82ea938b18ec0428c43171a251a3becbbb103e1df42ca49b197921e6457c860e917722ec0dd463b871626845e240af815e18ea115c8e30455120e2418485120120365dc8a3d101924ee4d68a35141918ee262863a917700fc5e1465795f20baa32ac6570caa39c47398e691cba30a472d467d978e2cf41de467b81b2034c2bb44db89b62f22131c2630cf9093e131867a8427084c1274191832238a23c3c18f1c5519f645d867c86bf22ec801425786be3e547d7425584aa1e1c12b8f26926b095479148bd84aa3c821afc35f117909867d982609203036c4e546d78dae2ee2378c6f11771231e4638bbc901f02e44e24015802a203a337c0af0156258c4a94619816a0fdc337861886770cec09e853f12690c0636983008f871f0c5e4426b977e175404a826b00b60f82451c443010a27745dc415f880a24020a3c14702bd15ce5e088db0ae51aee35d8bba90d721ac5df48438172228a366c6cd1779206e45a881a8f1322d45e088c711821e2413b473d8fa21cf2173c53b05cd1a464d8869088e711cc17d86b68b6f10142db4487816a210a1c9c487072524be196848310cd1436332892e89db2614217898f0cf1124628684ec88f311e41c282dd09211f7e49d8bc08737086406d839b0c71136621987de812711cc1cb82fb08c502265e4808901261362370c6e117851b064cf86c0922f08145d98916897306f425c49df8706110c17f83e493bb288436a8a1293b72e34592496192c6258409f49d98ca21b1a4ebc483090a04f24eac7730b01274e2408bc893a33ec413049cf8cd620424e2c9c5178d00ae028802a939b04fc0dc87930eed203e244880e9397037409e49c98ca60d2a4e3c0cb01f12716363877f0c2d1dde3bb82c08da3199436849c385020a1c43749c18ff6050a4dfc821125220ca4dec823102d1f165e386030f8926ee14f87448f4b0a7c3d247f584361fd24dcc843027d26ce23e847f02791a9e2da86a708fa04f24a7c94f178d210e05880ad1085190e321867a935f0bfc5e4498b930e262c5e94253847e094c1d387cb1c1126ae2a0886f0f0526a645e8fad06bd269e38c8c5f0e350f3e41183ce933b042c0a1499990f22ee24cac959147228324c9c959128d262e79e837f1e7d261e79f8f3d06f62f0a322cf3d187e3cfa12fc64504bd26062178971947225b633589768bfb17f45cd8bc092d72ee451c857892d328e45108a1883a32eec0e98bed03a116165e0856918e61612202c4051779259e3e68af915a1257e4a1813f12c22832356c6d90d1e1ab20d0c19d034204f24a9caf912a306e4565494f8f022b741de41358ed204bc09a83f4929b02440a0494b977e396c28783099cca39ea163c047061108061008c75058d25260fa81d4928f285c63a8a0c87ab2cfc1ea494587aa2f124a1c9ab135e04fa356c9af0d5a15f21c9c39305b20c8c4074877978e2cf443b47b9836e003419a80310f712506018834a8a033a042808e5b1cc91a665de8b3f0d3210c249fc3870b9a0f4a49dc27b180209ca49cc6c70c0d0c461888bb8926b0bdc1c286b68f7304f41ed802a8c9b19a43dc864d037524ce5108a0e925f1ee431d43f9977e17541fc492d9ce2224c73948f597760a140e6478397860d3c617834c8a172f0c29d83d682a305443c18bba89db13b42858bc902822aa447a451d811614740a0491d8d1a284a48cc8bb2001245661783c692272f242af862892232f242af84de921b13ec54d8bc892132d94597490787c630d41f04205840a2f0a482cbc507962fcc1e242e385c60502481c167046524065e2890105ca1f645e34901978a10d41e548fd91fa2f1a309cbc90c2a321430948ff9776150447d48fd8c2e31fc2c848fb8076072a1ebcbc3064e0f5a47cc1690c5123de59f858091eb000c0a148f397862f1c17283fe91e32f0c21a872c91df10d446f48ed858a2cba259cb61165d067e5dd8151039d057e0af819f08d911360a784eb096505460a8844d178d23a67948f491e2a140a1e6c8d30799082e1c180cb0886211a101ce1b1c3a080c105814088031d2420042a9967a0aa4470c2e5178d237e5e182e50a760d2a46cc1cb00ca073246bcbb90ad631b42bb48cf97860b7c2ce48cd8cd615aa464c15f08d9219e1c282fb0d7d21965dd878115ba164a393c8db0e4d0996805867f0c8205e41329017205612ec293831d172221923b6cbc3069230f41a843c1978a0f0462083c28cf305cc0a1466f840a2f0a19fcbc10dbe2e4c19f45738da615ca132c2650ed9190e433867884bf)))) (q (q (ReplayFast.packedGroup 6 0x19ac51e897e89a728e44bf4489917a3cd2116c22d019e21e46c1441d9202110c52044179792122417f88f8882b0c4c64d8606876b081417283d486431c6c38c89a7007e231c0e542e385c60ac40a083f506410e960a8861e86ff3cf42178f3e826f084c73d8e9080132e3400489510db204da1b0c385027904de5c6800912a204dc5df89b7177a20f45dc413780122e344a889b715fe2b2c3eb8a011776220c5e0840d0762296c5dc8a39108a173c50c868d06c200245c68951136e296c5dc88450b9e10341d88419083a25a45e28bc306fe00245c68951136e220c5e0813704361f645924137971a103456b800912a226dc5dc8a3914b6220c5e08969178a211450c8a1d0b9e037420e8419181204dc346866b07620e945de87570d92028427d83e3059a0ed453643a5977205545de8b3d0d922c9459785a309122f241d2863d06290dfe5e382e50c5e0b343238bbc86c32ef436489690d1e1d5c5e28bc301420e0c1b084150f3e110c20b841110420da44f682cd022e231c143828107c2134c158837f02e60d34200865c86c32e344b48bc5070628e45e18a190d1a0f741f182cd104218bc1b083b708460aa42fd8b248cbb00fc38e46478eae1b243d0463d91a615aa317ca3914321a3453645cf908a265227dc3dd18820f7a004c009177113b63ed89a889d32f1c23884c8899b1e6454844bd978e053c27584a687ab0f545e2441b829617721ddc3c300ae0f2a117c16b08e9084e3c38212841f1e1c25e41e78f0e08ba0f1c7870cb904363c381e281e71e1c0f3408b8f0e083a004ca39136a2e34004868d1515002620d80f3171a2bfc5008bbb178600fc206810d179219ac51c80b3016a133444189b5151224a436a8a190e0200240508576801328e45c686d5143228944b48bc507060b345e1866b07622eec5e08aff07760024045834d0d6226045e388d9050e0a045de8b3d14d6191c269837f12ed134e1c183dd07c211140c0441b971a28e44da8946821b19ac51c83b1136a2bfc31e892b112208144bf8bc306e600fc1a78349064a295a079cb8d081a2bfc5008883016602d426680f3014219ac51c8bbb178226d45c68969128e1b545e28a1917861a345128a89059a24ac48f892917920e0c1dd810d0072106c5c6872a88372e344a383830daa286450e83e107ba0ac43cf8419082e05cc0938403177a23ac46982ed083504361d88bbb15fe00245e186d51776022c1a6898111b20a1c1408bbd14d225c44ef864706de043220dc4d116490eee16684150e560f72086c5cf030100261c186d50cd628e45c683f114c60f941f08bbf082a1e7c2eb85c911c6002435888d7024e2cac5e38b31107503ce5c689b512d228e44da8b8d01e61a3454540f394722e34441840d136a043420d80f3178a28e41d889b5171a006400f86d514ca2f0c5368929070613541f8840507920b34495862f14d62f22079ca890cd628e457f8a011776247c276892b1792043c48f8bc50cd628e420683b115fe28045dd80b3016a1334000818b01e61b545e18033007219e4200817302820ac416f84d3080a2f145e180390daa1bfc36a82cd07762ef43ff8bc309d20dac54144e98daa2f0c2ce832114be13a427d8747178e29f430b47ff828205cc20085768dff13540b984010aed19e65e087470e3a0a7c47188c7150a22b2276cbc507061b545e18039150e05cc2008576883728e44da8b8d128d043651c8b8d136a251c5e2866b14722e3420683b1016602d42668aff1596280444189b50daa28645e1810d17862f143358a39136a2bfc5c68019003e29941a58325083610544b982cd125624a45e4805509aa175c2e48a66821b2a345e186d50cd628e448f810f09da2f0c36a866b14722f041928977177a29a41a482e5178e2cf452f874708021bfc08644ed81160d344c08173003610043a3829f11c61ffc5df8bc309da2eec5e0828511ea27b446c841f0a3913b652e88c70e3a2ef434a84ed0bbe19e2546c82112fe18641b9834892d31b544b44a8b8daa2862544c3b1016618645364a87978a050415882df07912a163d78bbe95070ddc4bb4a7d8efe1002536cbc30cd62bfc410897f064a0dcc2ce4a6b8bae172459643f987f2085c5df498182820dc44c04a5f88420a7c4718a5f177d29a65dd842f09da236434a8749118e0a1438e4a67880a2cb2532c66b136a02cc10286190c7a0b344948bc907e20e0c5318bbf11c625aa531c5d5012a0f8233cc6790281297e5e0841f0fe609ca52ecbc317762f040e688d9115a1fcc28e43b187622f0a52dc0b112a1296657f81b915a9295e3468959171a0ba252ac53f14a714ec2994a5187c60f8404282cd12f927565de869b13a91f4e5e0829904e50f1e1e583c705be1f4a527cbc905fe13c40318628949b28e43724a4b8b56180a524cbc10bf228da523cbbf11c61e6435184fe948b0b3417d82f711222f224a8caff12a101561f3805507b9290e2e485d716552906213838308450cee162815906751dce3b9819e947f268415c49bd977600ec44f490d816a02c433589e08f6339fc280850f0f61218648688610281198e33189bc9127224c5de4a37978221d460087849073386c41c8e1c81ff19ac46d80fe933b3cf44c78f3e8ef339f472284c28b2b1de44ce85948eb31d644718bb882a305445de4a33977a1a4c2c04a2f8cc6) (q (ReplayFast.packedGroup 6 0x11ce1c2847282a705440a9420f896e083a253c4a7178d111e01c87bc882b2f2420a861516de111a452c373138122564468895114926c646a88aa80a708cc029823a8f2f26c45e44625977e1e5c31246d98db21b7409f49939462264a447c79507f9103e7388e73081e223a1d3c3a7097d12de72284b68d5f25644988a6a89ff2efc5b686af11c61e6427f41db83b609824f8c9f10cb129f67a48a7c937f0544310423d8bf626fa0cecbbb050a067411e4a9d8fa22a72104c2cd0411099633a8f8704c910ae354842a960705940a04afb94722082486c8e312190c365dc88e30619048e32f857a800b0e9c0028123040510f621e8bd2833f07340cf8afa81c32e3c070472981921ca40a1418798da061a576c72303a605441de42b397821f7c15980c7046d114e73884531ce522865e48a97124a185205dc0c1017602fc450424d9cba39ec3bc8aed125909267388e73125a0934124850496030d7c80b49bf88860c944df4715807e1c5257ecf3d13123cfa57dc8c70b01129e2568c53094d226e4d984628f531ea444d48719e7a3cfc4ce887095e706e4578c92b11212bb63d983a684eb000413a46618cc2235a54fca9f10752aae200831089232aac24848e997820f6c205464594fa1914474490d8f2624320e5cbbb0076072a575c38303020f9a099c133026909967ce864313a224641324ae99d2a079a537d01f10c240822f9c8b50be525365e1803b14dd00264ac8008808301044a64ae59c4a1962571c3b115a11af644386bc95c30dac46746938d26217a569cf4714f923d659f8b2490ff00ec47a4791848a0e9a2e8c79115321dfc43f85d095870e9c7284abf91b6273a55cc3a709852ad63c88aab072103de0dc80f69567197c409482d9c36387410181711059084e748821295630e9c7288e64895335b45dc8d8110f212a2212cbbf0b9a10924e0c9c117852abe4ac8008955b0bdc2f149c18b3a2fb41a847c38f862702554d01f10aa40823adc98f0eb52a9e59f884c937f0e6421680cb084515e65dc89bf0cd628f42bc438b8a060e2a551c0cb0de226545dc4a6f978610b41a5490f921e29ba550cb8d147d038659f8b2481bf038406f834a89432ef45a584a08c4739c43118e7280df09cc037839c9243256456a47ed92421fb2160c79305811df65dd87bb15ba1df2297c1ed0286197c297488f911e2f5230dcbbb103e1dec30d478f97921e3c5558414953b2e5c46a88aa95371e042c0461195521842548c6d5177120d66438834932f38244cb4a1594722852215c085177206e433588e3061a10ac35183f710652a3e410811708051e2e3c5875a951b1f343c98776936324c44d8499784ba265a334c669037521b6233886c932f0e9c42b811e852f265c14b4835817602fc545457f8afe20d2416c82d1062050a545cbc90d8e18541c889250f22050a4dfc3f7137d25a67388e7a900b1e441c84109971a25644b44105820a10c40848804937f19ac51e80e7137d22fe46288bf17a92a2633388d6950b2ee44d08b8d12b225a2541ca83178125f64be8bc08b4b16fc2d2497d85020a3c13d497992f2318c4be4a8385020a4413d4945905a0732485c90b128921c64c281428a4f2f041408277852209da1d5c66911750c76293831c84a7094c6508a21132e1b5451a8a1484a7265c51a89dc823f38cc08f825284cb0eac13245db9c66047c438438b8716176a1b2c38b06c905fe08f817e8953047c71984a884bb047c12e44b7823e38cc25b423f823e08fa067c11f019d0e9e71983a68c9f38cc327400b9c66002c7208e5882f30eac0bc431d87560c7253ec38b1eb929b67198e3c8cb338cc71d45e787163d7a14bc9590cb10476333897281af035c14b8143023a179a3b3cbc90f1e2a6420a446d90fe1d9a0a5c14b08d926c65b689b094d728f4410415d82ba11b232cca21172e1b7c32c40f3972e1b7c455408b9c660e2c08f80f30bb62214045486d875605dc436485590c205c442a4a6982a2185a533c3b1039929961588bc491f72f0c1d88add11f62eea52fc8610b5d1a864d086a0922717544894a5d8cd6039c3724a5b9612157c0d249df9472256450848158cd62bfc40a423d977600ec11e49a9967a2c924d3cc3b069126060428a3507bd08f65dd814b0397152c0e5406780ce08f24a0cbb914722332227c44f0ac1247e035806903a523e60738a4c914f2f0c2a58348910b191479443ab875622145e4907b16e241f21d5c3ab177d221683d85d720f9140673585008deb1bd446d88aa8c4722141268bbe85a71604169862291072efc72e8e69114d20f62b5870103751ffe5e085ff09e91f6e2e985608fb300e41b887828f4300e41eb402585ca26cc012834a8f0f246480b476b92aa256c09f4757807e0d2a3a3c435128119e621a8678844f2f1c17282268de7069c37944d789ae083a285cbc3028200dc2854653978e0b943a3403f8ca600fc5dd407981360e2403c44d9850e13623a3c5ad0b791bfe09e83db04da18e2036c06300da08f2364c2e50b3919e601b83548c9b1b744ad864c84bf182412f461387ca2ff41f34121822e0484309465d864e2f0a184ce71049239ca091c24d1c8a39cc72783088233046409186128c8f053c0e7463d94761daa269c95909a5156608f8bb91b0221e411f422d845a047e2ac8bb8822b045408f86128c5f) (ReplayFast.packedGroup 6 0x20025d2cbc70f022b74367434792b20d1a48ec42712392e8e57b8aca96f32f0c4b9897f03760dcc5bc4b4d969a2f1a5d0cb611645140e5698503130a3cf25cfcbc10f5e28da5cec383108d183e2ec85c90c1d2e6e5e1832f13f92e56347813e96630b3449886128e3b2f0c1978b308d731c7401fc03f17851a7e5e183350d711a2e20285ad166515f6345869f0af92dce5e482ff0d0d1e460cc882a8bb708b43c8411f8bb6047c5dd43df85fe0f7a532c01f003218ec4d08a65120d1d5e2ad87688c2b2f0c19387568c0b28441e945d7918e22d41ce41918322386c0c7818d1bee37d46108e1c87f72e3430241fb9792175c5b94081864e0fea03ac08100e900ae0fd8614802300440154841935a21025b4cb69178d14de193853682b7003c0ad45738ae62f02263c327098d2b8e2a08ae28a932cac6548b2485f30c8c17c428d851a152242fc9b710bd21fe43f89f097232f0c21386b895d72f0410d897c887b10f45754b89803a00641014b878046007c10143df8baa0f7a5c2c3b115992e065e087af0f091086210832f178515e615886128843108419f8bbc88432f0c5c687f3064a107c21089650dc60ccc55787cd0fae09cc3e98bb9053e1b542bc41c983922eea5bfc53b004d1f6e3ed8180932f2ef43c088c114251e464cb879087af2eec5e18541007610d41eb832711b223c416c86f290db2e3c18044e1a04e419443640e397720bc435280e289bb2f242708c1709b92c2e5e085ff16152dee5dc840102861a942bb4b79807e0d32241c1af0bfe120c4154515977a2cf436641358a2a2ef2099c135026604b41fa486597762304432453d88de17fc19e853c96ef2f14214807f0785145634a851496e31ebc13942dd8a821e0a03ac2dd00ea0b520beca3902f92dbe56e8bbb00762f0a31bc2fb0c6d2db65dd85410e8101061dd804107952dae5e28435006e2a1a5b4c781167a166a5b3c13d116201440f746c9978614ec36442f985f218da5aec96514292d5e5e2838505b20f225a9cb8d15ee2b9e4ac8a00904f2b9c413448b891612342cf88e88f2338245dd8df50a861e42514ca290c512d4610d82a6969f2c143174b4596c60a9a165ca310595289e5e382e5144d23de47b8bbc96872d0c5de4a11968a2ef23d0cbc30a82006400d87a0919f2f0c1b58a3902fa28445e2868d119d138e5e087d109c52d363c0867c96931ad41e343d5978a26841ea49eb858a27aa5a2c5f9067d106e20d8bc6968722cc25543ff87760ffa5a0cb3d135a12ca2a4c4390a91245601e887a809b015c02683e2875f2f0414283ae805722c401543c5978a24541e247b19c9e220c73587b095372ef44608a9a8e331a6c510871892d72ee447186d50cd625aa1f4c5d507d1015622182ff00a92cee03485ae966f2b745664035977607d401a8aec96670b145c68b248407080c2a18bba96632f0c21388de96530ac448248ef898a2b5243dc8ef178521765e089010f5e1f4a323cbbb05621ad432346ab8a962f0a2a4c5490fb91a165b186a310f517762a0885c8a7b14f442e45c788ce1fa43429028894f1bcc2a0853280c7018c02f84a68a6b053c25344498d5617721cbc4490b8e14d219cc39706712c9e1b286748ec32d5c41d45378a6e0dbc277429185221d8258fc3cf1039128634d84a087f721bc1fd859c963b2e4c51f4b1b8b8621ba58bc5d3089d24465e4816d122102360d785ff0a65021e04680868f732f1c27ccadd077913ce27c84f317a5021e04385ae82b705240ad87b88483090443747e99792402c18387e8949f2f242e48a4e962b192c09f49b1979217243164233977e172c0b68232898f1504263487f8972150c57244179792172420b46bd8886108a30ac6bd0279117e440845e8627185464383128f8f054444f47a38036006400e87c68e8321fc5dd4627916a26c219cc33915590bf65df8bc916c61e6417e86270f4603a43a04b13925229aa3fdc8d50fa203ca3a0c6070ff61d040a1479d8f3a25aa114c6a3068905e60bc822881e722d40794b119442285210ec21d045d2c3e4988a3d11212c3633580e684c33e6413048f99772236c51c88f896172f040d189ec94f729ec4094b07814213ea1f2c0a107c9285636a8a1494fb01a40e7483591b2050212dc7990ff5085610a825a81772f2441a80ba92d31b342bf433f978222d419f4005800a25a24a5c94b042515ce45a857294db033c12249fb9e962942439cbc1032a21ca4cec8450eb1140e5698a7d133a140c49684d6901b2ee433588e310191a167f986848ef30e1c0c083e2849b3e247ce40059cba2efc12680050ef121065b28840878f2f1421a83c6882f004c00784168f73005c00989fa8eeb02d43ba42558022003c3dc41e383c60952086c10d04a908360f1820c84a30434106417982f2094210ac1790429179e2f38f7494a3179c7b94191832229b20c7c18f14d9079e74b81e68cb3389c32c45d98bae2f245b885d9177d00960128bc281af035c5e2441d864a107237fc7af0dfd28ae4838a509097258442545f38be62f02084c9a102111f663ec8bc28e8f1d1c5e1491392262f224d1c6ed145502be05580ae901f02f4407493387e217541c18443012a0bfc1f44015802200523dec2991265186605986188d2711bc0cc853d105518f64d18692896f23ac31e42c985922f220a3c485028d))) (q (ReplayFast.packedGroup 6 0x8ba103c0b517e10366237882a81a7034c05b80d9040e19ea465c2bf176512862508bbc915f0f6447b48ab8f6e232c45788aa854b249415242b78fa20ada3dacca1147d0aee3da82ba8def1b5437b49a3934229ea4aec21b145d052623d81b5029117ce2f98bc08afb1b9c2be43e787ce2f0247ccab5179123264d68a6887832cfc1e0489395c22f0a43fc3231559153e1c388c88653328451f40118652004223ac9ad14c9064e0c98474886710cc2a745378a6e2f0a0adc1a902b502e605c88928eab23e45dc46d3968a2f22106cf1504190e1657f8970821b19540864251850a2852086c755021908364ae8df7031a063c1c289a304a23a24106895d1bee06340c78e451ca61ec44f880cf1b0621fc3698a9c870b0e14128820d1d122ef454b8df7031a063c7228e52952f220c4f880cf10da360a4d1c95d1bee06340c7800b0caa3914729495d92ba063c0de80cf1b0125760058e451ca6195412889a2815f257405749a39d122ef44d18bb894c3033c0de40af8cce02ba3c8c4810f2127fe0b689fe90732efc72d850f17bd14163118b89107214124ebc2e109dd0e1600586551c8a394a0eac54b03a90bde1c282f691ef275c29f8bc9152e2f1a40cc96115a902267f98a611fe9021e0448087069111d60b484748f872ef434d88f68f2b3ca479886448b0b3144379853e856f23542c240d1856e1e5440c80d10f850e960c583a48e8f2f1c5e18bc505ca0e3c1ff46f397860b943a3414b8de6052a41acbc5070e2ca216fcbbb05be150441a493f87320a82322c64515a524e6508893e8f3b24e45e446b7942212042d142fd97922be417e462797261b7c3e886268c731adc5e3434197721b9c354879c818b0d041a180c500fe18e2047c08f07c129ee5c68aa68bef0cbc2fb853293a71cc43c149b1859a24ac4894567864e06bc2b3447382de1e644e989b084230d042394165979205942758210845f1ebc117813c94e729cc53d47178e2e1c6a517c5731779198e5178c830cc51e4e46388b304f1180610a860102f10af65e382e50a7611bc22482bd04ce19e215dc7930575224e060889284d32f1c2a58bc505ca106c2138b9104d20ffa5fac437084e277a5f9c2cd15f52fae5e28a8490ff21fc6fb88c117792c4e1fb8b1290931f544b1884890ff21fc0678d808def238c37b4a1583460da218fc31f142913d611b85f909e91bde3358a390ded2bee4ac8afa97d325645f548179c12150c5f447558f622ba2085c7550bd5040e0858103102d0f161e28bc896bb154c2ad8bd294970cbc5ae46f5947222da24fcb63090e127a2bec9b70af903ce3e886f501e62ef237ac8db1771176e2ed84c280cf019c5df4673936e1bd228cc96507621464206454f850e17a42a78a4a8ce319c433988851e6923364668bb8969f24c45a74bf1947224ac3b5897284572c141154245845a09125f7c66b11c61bdc37245f38dbe17ca5f6c1f910390016002821297d72bec57f811712e12fa67088ae497cf0b7c3594905978a060448245e3865a178a5f2cbc3066a1d1a377cb3d134d0f9e10d887281eb0f9c1f080850ddd03a607480f506212f8e23887f4939f2d844cd8b2e853b0a3c14e8bd292432bdc490491192221374108816f139d2dfe5bf8bc2939f2c244e74417979215b420b485b864e216a5f0c70110952f7e7348e7e97bb234c4758bd497b72f2457c86068af32bfc4e7443f887e0fac30941f5870615e201ccbbb03ea00e42044bd992c62cca5e8cbc301860f6c14982d90e592dbe347885e952f2d8c2494a69812a2992266caf909990f163638312809b2f141588141009a0f1217bc2f70d7d269e2ec85cd165523f654b8a990afd07be5b783b1134e2f0a025c04b03ea07ba2c8ca6911fa16441d881c8934f269c5e84bd78316187a3b3c76717912ede1b58bb697a30ec45b7834a8dc7256437147fd8f021ff2024c2670091250e4a189928e7f1cfc5dc404985be2702012cbc517860b9462980250092010c1e1476795f21d9a2c1c5d90b0524b64968bb8979f25645d1492d972e0c045de46bb9776152c35d45058612141449646bb8d762eea5e6cbc505620f1235dc6bb0d6a0ac401c872291f319ac47c48c98b5a0a8242dc53b10b505260a488c8905714ec4154b8597860b942ce86c917092b461d8853b15a12d2620285ad0a91019e0b0806692932f0c21a803b0d61225e7fa89188acf14ec2b3853286430c845e14377807225220aec14902b906ee4b181ba82030ddc5e140fd81fa0402283ce1d1c3639c47398623112e141a470cbc30a820c9c3ec445d978a16b438f41018202117212dc25b179115ae073856b01b2050a0e6cb4903990f065e28405167a23841e04bcb840a0b945e386c70c2d070e0e184ce8a073cc456985031e7d08d63118234976f0b7c1a84bb59792154c27284dc89e32f242ae848109e12ece4d9813d04da2ab616d8aac8543172415041a7834e0cd43894397977219ac07542358a1e24b45df800306120502018c29d0ac60e5a008c0c70062004202cc04f00b208d2301c2370b450c4e1898bc885130a243014bb1977606543a04baf97922bdc450420791ae081a5d6cbc5085222725d5c38716492ea659e8548811b0cbc0464ba78a820a4c3c841f18aae15945e9414b827a14fc0a541d583e2053c0ea46e3972e1b8a400cbc908de) (q (ReplayFast.packedGroup 6 0xe045e1488588de09962af808c825b4194132894b1c8a393a003c12d000d18be57f862e82ff05fc572467786ca19da04bc54b012d0126494897e8047008c024487186f613ba1e5c3cb178d1ce639c80fc90af2f0c1728be48a730bdc1ce44398a7216cc21c8288908f2f1c224871e908308dc2a7408d8a760232342c3830842211a246c46d0d09003e246800e907f18b459242418482099a048c7d1172e0242415c443064a2902344caf904b5179e72e8f291ef6036455c8f1d0a063cc42f38f870d111e8e14288fa8c472eec0ca82850c451d1e04a83f1120d056e0088bc5086a0e1c465815b08b9111e2238bc2848717ec12147238ea2235c02c4715807e1e0a377c63b175509965e48bc7060e3fd48198264897b12f426a42658ce2191c1b282648d83299c576467b9e3e3cc432241d5850a00ec0ea41cd978a2eec01d81cc817339cc05c8e708043008c010837e818302fc06088708c8f3c541f441f183e216c448246278c7a1b0409f425f978a3d9c1b3825e8c472f141c384350076152c1dd87a30c8d18161c382b1120d08a644082288b7f12045d344a587260e720e5c4a50395168e5e1803b086a0b944a48c3b114d06662af8481033114162df85a2868b1a8c1a2419983321372121c4710a09001e12180068c071d3c3a68314874f00fc3914213874e084a2fbcb8f1751036672e80d888c72f0c192837108c503f607e8733028517be37788c887a72b0c1e945bd8bde2c5a282c38f0b5a1fd227bc5b10b7908064ac820086570cac35f43d39cba39941e981e689972cf442044ab978a10d403f830888ff04dc282821287d33c741f440d995860362226c03f06a108065c9820088372f242ea893487d320ac1f443df912e405a1e9ce4515710f2e23f841a87870a4c29943bb978a0b942d683ca86ab1a3c0c44309978a0b942d683c285bb0b745e142d78a962f0a12ece0907ea09741ef414b93422cba0a2c38b0612188c1bf40d99cca084a04bc2e506a902465e086ed09ed01be78e867a808f0e1c30240439786010c1728bc513420ed45de40438c662f2454280470c662f245428bc50b5a0e3c21383c3031614ec197848100860b5c2558144808f2f045e285ad071e109c1e1818b07960eec29d832f090216745bf8145012205042268b431775010e3198bc901b22a145e285ad071e109c1e183cb077600044ab84810a762eec0d185f70866284419784270b5a0e3c0a5800d008e010c5de86030846189c2dd809700de2d720a5c4810a762eec0d185f714220cbc226814b085e0e145dc414b86aa00cc11b86030996052a10fc223115103665df8a8512ae18cc5e485cb142200045e2838f0b5a0f4c5f1821f1782036457f87d10eaa2f020a2cbc3178e2f142d684270e8d003e007821f028904d609a8a8a83670ac441f40d9866a06cc06c42a184da0a82327c29301b118ce58280b3177219ac103430396c60c0a316c43507810d862d6860280c30e241b0405f80c2017c0e7458b976e2f0a2b4cb8b15ea162a28dc4b9133109f65e0827d183e09e2271cbb91b0218cc1ef44dd8a8217da1bfc37f1785125611688171bed118e21689f087eb382432743e993f622f44428f30873b004409e439b978614ec36487830d1a1c521adc9631175092e5e1836b13ad08e604a85c3049608e21a7cbc306d60b841a7433991320d6c12a405b918e22cc1ce4057853e236c139402d97920bfc2ae83e908de137402b83f507362ee423185ff0baa18b40b7893516e6016c57f8579157e0a7c271851b092a0ce4480802d16e1138e2718bc905fe11bc26e805707ea0fa45dc89fd08c5138e5e281091771118e1f48bc905fe11bc02b85d502ca2f0c1338a5702121b245e2402d836e00b21f4c32717850e6e5dc8bc10dda2e4c3e884f684a7086c49c405b8fa21eec5e0853d1775015e02b85691771015e02d8bc908de17fc02b885b1785015e02d8bc9088602542ae846f16e60bfc37c81b707d2015c1cd813d08c62f0a02dc93300b6094c5dc405b80b62ee21efcac310ae127a02dc933012a2f242ea846f0c5a05bc49a8b8d13420f7c02d84e314421b54507866b15922b04408873f11150f7e49989a1171a02545e488a307bd15a65e08b970fa2236c376856889c72e34271493397722f245e2893308de175417f816500320ac404a898108ea2e344ac8946934b17e423b85328e7f086c5508bbc8cb3288c21680448af705443c08bc70b5a089a287cbc315c61e0a1f2ca7914bd09162bd873f07c908b61168ae50cb2269412242139c8a2ef409b82130a1e397455c490f82861b1c48749f1806e1b82268cbb91b0221e412e431589a20c545954049978610d402444dd9792157426e406596da019447f411d81561dac08e493593fe2f2247bcbc902da0b223aacbb90dda1d52067c0cf15ca19644d28a6c8c9f29847088659102e37dc536410d8c9e04320bfca6102fd22f67a68a508bcf3d342f34671926a19c2415c9351e6d1af645e86708cf722f479b41e79cfa079a109ce7d042506460c88e5480170644005418f831e394a261c18f1ca912fe0c7800a823f047c25f44b9823e130a24fc11f1ca108b611684b8837b08b40de40cf819e12e2040c081178503460688bc8818b0e0c06242bd864e0af2134cb8d093d01de2ff86f90d7901d603b8074845f09a45e141a18342) (ReplayFast.packedGroup 6 0x18ec3e782a512b22f245c68a4314b60bd43f38141006e04cc3b6842f04b325641c28bb8842b01cc5c68b2483ef009c5e48bc517760a9421a83c100fe020c0f88b3d080a10d44968bc10a761c8c258832b095e133c27284e7006e01741a487df06f20a420f8c959171a2eec57f8a0083af40cc10a408d811a2f0a0d8cb8d04d2121c57b80ab0f922062014cb65005106b618384e509ce1da43d3832b0fba40cc24b81b0811b01cc5508959171a10b44968bc10196009c5dd8bc5054a0e0c0eb842103ee2d4c2ff808d065606b442885570aca07c20fbcbc904ca2bfc50041d7885a075c5e28bbb00e62efc0fb8b53168a0cbc29d8405167a23ca0fbc92d177625645c68bc11792099457f8a0083af2f141c187ce835b06b45e041b187be08520d6c28304ed06a65e082170fa500a65c689ad1645009e0398027134207da013c02717762f0c5e2892d178200a44da89b7035e04ca014c073171a24b45e081af00562d4c5e48073171a2c8c2ec892d178206c4458800105f6219c4b28a5b177218a401485ce82672e344ac8950805701fc41f402982de0ad2013c92d178206c40d78bbb04b20bcc12c8bbb17862f14152892d178206b40d48061036206bc5c68a0310a6069459b88271612075c5a98bc50b6616c45e18435125a2f040d681a900c21f3c60e8bc90fce00ac03f813310fa2eb45b583eb004e0d242c1841f06fa00a42b087a7138d0bce5e38add171a280c5664133835a06a45e2806100fe21f45e484350f9e032c0994259977601cc5e18bc5054a24b45e081ad035201840d881af171a2c942028b3d03ae209c2304133888a0f441d682f309d604cc12c8b6b138d0a9610282e5178e1e0459e84f883ef2e3447a41dd935a2e345d041d797862f1421a8b770c81055e33a831c82a72f240b184fd059101ce0398109177102665e38bbb00760a140ca874111b207240fb81dd03ae054c26f815701320c1420381f994721b544b4407392b22f141c3892d178201cc5dd8285032a2f0c311843300762f1c59e81f917822f145dd8387050a06542fe85f90b0e07341d8840c83f307e42cf85890fbe2a0c0e682a30a8a060448283c7089d07e6496807317762f0414283e7177e2f0c3118bc7075e2cf45e28435032a2ee41c080c30de211c45e88b6d098e056400b871f03ba07e44f5829f094e174451c866705560a942b54471925a2f040398bc30c462f1c59e83af17760a141f38bbf171a21344da89b712a5113e10286c087032f141c38bc117760a140ca840b0b1e0e040e643af92b20eba1c0c3b107010ebe4968bc1075e17e42fe8bc5070e01cc5dd8285032a2f0c2c381cd076210321d7c959125a2f045e48073177606541d7828517722f0c311819911fe2f1c0a8831f0e161c4450943af925a01cc5dd8bc1050a0f9c5df8bc30c462f1c2658aae87032eec5e283871782065414281cd0a8a00ec219873b075e0a8c4828181040a0f1c576428994721b542bf41e98b520a22056c6e703d101ce49680ad1782086c5248b5300e506ae3c08add121d02b61c08bb9015a2f0c4968bc1047a25640d5899f162106ae4968bc1177201cc0568bbf17860e04008863d090e06aa1c0c073177228e44ac8af100e62ee40568bbf0c7a02bc4dc4309890e26e4422838082b715c422740ad925a2f04056821b14922d4c03940ad80e62ee45df848716c60c245e28387125a2f040568b8d178612ac0ad843505ca14e428c888886132f1c3c08add16d22e344f586eb12c61f243258ad508e221da056cbbf00e6121c5e2838717722bdc5e1830903162d4c5c68a3912b2217c2bd8633027e21142628899015a199c56a8925037611b43f7861e894b239c51d856888e329d4435445d8cd62c7a08fc11f026d01ce03981091771113e151844e80e72f145e485c900e611745e3804712b2153c2fe8aff1401117656e8b8d12b2272a1c0c667037501ce3dd8bc3125a2f0410d8bbf171a0e0459f89a1121225645e48a5b0b1e16845dc88a3178e11c41118221184e193c413845d178e088c5e485c9035a22c400082fb113618dc03985ce88bb1c8c55743818f762f245e2892d1782088c1108381094a2f0a1c0cbc311462f1c5e4847112b2296c3f38b8d178a0e1c4968bc1044608846138bb9086a193c172845d104e00dc1a483810709228e5c68add12b2272a327c95908c2214c327424792b22e8a120c247048122662438961098a221a29cc5391785225e46888e717a9222e2ec8628910f211458a4869885a221c211485b859a2082391c55f0526294a38fcbc1035208843ef46dd967e273a340c66716f10c76321831c8cab2f1c2d688f28c83221c1ff45bd8fce1c7a258c53b09610c265e28435061114e601b8371069105fe067886902fd08563418214863b171418e44bb9e2a1af218ec67f13a20c743c38179205612ea10ac31d2056085425dc4bb0585095e7cc825686bf0d7c34044bf92321a0221cc4bf0ca9002e0058654863b41943204177a0ca05da161d06506390afe15f8538814b029416143e58e462ee21adc5d907c90c0e36e835a83ab06540ea42298ac616f208ec229177d02b6056811c840f0c0c5e440b38166081a1c6c46f10b50cae2f68438812302445e04323871a0caa11cc239177d0ade15b8bc0823f127c08f42f786460bda008c00d0021127e116849e8703))))) (q (q (q (ReplayFast.packedGroup 6 0x1d42d18bc4806b2f1c59e8b44803701cc5508b8d178a2f2401b8073177e24b45e08959009e2f1c59e84cb0d8a124c521863b136a0bfc0468bc3086a006c04183f100aa023c5dc8b57073a0ba40ac8705018d006e5e18435003a00ec2c58bc7167a2f242b6892d17820a140ca801b04ce05043c183510aa20814152803480372f1c5e4892d1782007414281950036058c2d7835b00d2247c3d18b68818f28e459988451511023601b8bbf178e132c5e18327155d013e01b801d0b462f1201bc04f006e2efc0468bc2813312fc270408d9346007401d807316c624b45e08bc5086a2e345958493143e10140af82a9178e0edc35581d5012e01045d883b90361013e0398aa1178601cc04c8bc7177e2e34362863b09962f2459e8a4312b22f140468037125a2f0400e8285032a00ec21a80cf0abe2db447f80650a821cb416e851d0d6a0f1c0a88205077e0ef455e8ab7009e031c06186f117a22ee4457815902d228e43148b33059a1a02027c0f90a2a013c24d8a2a819f2efc04c8bc70996002204ccbc5006e252400e408d80e62a844ac8073171a00dc00e8bc5011a2f1c59e878100561ee410288f0811b2f1401b8949003900de0398bbf125a2f0400e8285032a2e3401b8b6300ea124c5958a1f178e1014355808d00e62d8c59189b5136e00740d884c50fe20c245dc408d839a2f0a01bc0370a5a2abc5df8073005101767bd836702ad00de0398bbf00522a8401b8529155d00de5e18073177e24b400e8bb9006e25945c68029178a28e45e48bc1050a0654046805d1ece01cc106892d1d1200746c08a61011a37dc06784c310722ba45dc803714ae2efc5c68029178a0d9c7bd8fa517820a140ca854b033a1aec06f812d0a420cd419683c300c20b1c474405d978e2cf43778a430012150419689bd039a017437883db13be05644f386670e0a235a02ecbc1032a2ee43d5840b053e017404c40df803a152c5e2892d17820a140ca8b3d03961bbc0e6408d80e600745dc803714ae00ec5e28bbf12ca2e3437a802914722f24152808d00e62f14152801d177200dc52b803b177e2e34014854b01be24b400e8bb9178a152c5e081d5054a295c5e48b3d0dde290c3e782f50282111c12c40df9e2a0d24557801d0a9624b45dc803714ae2e345e48bc1050a0654290832d01be2a8c1ed863b032605a402e87cf06ee200206fcf29125a3a2400e8d8114c201cc5df8bb9006e25940148e45031e20e4574848920162f247bd8bc506ce3d9c10684bb06ca19d47d28ff50c860a342a58a5717820a140ca87ab0a4e0a8c06f8987131616c43e240df93f617144e8838503ca0dec0d682c8811b2f1c3c08b3d15ba1b1401586cf0f72166c377856f136a15040a98027098a0d2448b842f12361444104897b0cce202c3cd403797862efc01b832f001100de0398028804f2f1404183f107910076039892d17822eec00e8037004e037c5c683290e7e023457c8a0081bf01cc0138b3f006e2d145df408d8a4a28da03acb3f16c6052a013c959171a2f1401b801d177601cc4968bc115ee2804292852900ea2efc51b82190b0a2f1c3c08b3d15ba166c01387b880eb14a45b1849316562f1c5e18585086a019e03f83c0806f00dc5dd8bc715ba2e344ac89ca806f2eec5e48b8d003a11bc4ac8aff140100ae59b87c9167a2cdc3e08b32803b2eec00e8b8d178e2b744ac89ca804f2e3459282a7022226dc5388a77098a0ad440c401d80e62a8400e8bbb0056009c01b8bc2804f009c5e1403780e626dc4da84c50c762f145c6892d1782004421a82a516a60c9c29d8067006e2efc5dc80790676245433286eb0375019e1b88678806f2f145b18493142e211a013c92d17822f1400e8073171a2c8c5b18bbf00f200ac14c85d9004e2eec00882f7086a0afc3d7816702ba014c1338b53064e1b22015cbc500e600745c68027177624b45e08af712b22d4c01b863b136e26d42628ad515ba209c5e18857086a0a943e78bb9147200ac51c8b8d15ee13145e1895915aa2b7c5a28309094a0f043f787eb06a62f5a015cbbf00f200ac5df829900ce085c3d78293148a1afa015c02b011a2f0c10b87af052601d435f408d946e14b443d80df16d500ae5e08bc500f20a645e184350f9e215c015887b05aa2dac3d780f104f900de00e808d177601cc5a9895915ee2f145c68027125a2f0459185d916c62efc14c8079177228e4427803712e619b45e182550352025404183f10f9e2d5c03087af120506a657b895900e62e34591803712f2213c5b18bbf125a2f045518b53054a14ec01581a900e61b0c3628448835310bc364406780ce01b42564037971a2d8c5df8b53136229fc15a85ce80570a4c29681a8803b01cc550803717762f0c5e28b8d086a00743e7863b005500765e482ff0ada1f9c13382e303c226d44db84c5003a0a9421a8b8d0a72142c413846083c32e34015c2f700e62f244968bc10e5600ac0f08169073904ce5f98912806f01cc5c6803713422cfc5924037978607c44da8bbb136e13145e284350c761f3c152803712b22f245c68a5b0fce04cc2968b7f0b7a05042c182f4826707c44da89b7026507c60398bc5086a00dc5c689db0d8a1b0c1e0808303e214ec29688f2806f00dc5e142159ffa40ac3f4817703ef119c1618600806f07dc10a89b5177626dc2628bc5086a) (ReplayFast.packedGroup 6 0x296416080fb02522072036cbbf05322f240b685d50a8224bc2af83270fb2153446481cd11261214359814116ce08640364163978609345dd854117721b545e081af1792157c5e288e3177a2cf40ed8a8d0d9a290c5ec87d51092199445d8649106e050c5f482ff064e1f6412a86b50562073c0b18b3a84ab238c36a8b3d03b6290c377866501e909360d38bb9179201c45e38bbd08de09345dc88e30daa02bc51c8341057612d2126cbbf083604ca11cc8230ca21ff20efc775167a076c5ec850c834f2f040d78bc3178a2f244978bb9065e17fc4428bc7034e2f245e18bc1110a01c45e341a7977615042418a4110561b540428be915fe25644b68bbd167a069c5de8b3d1772238c0fc41a7977e0a645c08789029a00cc0d386c51666077c4f987cd0ee61ce43bb401983c60062096c12d0c89085634a89bf0641072e35181ca809f0d7c02742139ada08b42ac84e284232a344f5420d9ef60d9c2e241f7971a2ea20f9cd6d1772360443c84b883e33dec12f40c1a01600b45808ff300a902fe6b680be804327ec1f48021018220b406c41ef967a17bc59240bf817e26620cbce5d1ada08b46c08559093e065a024caff0cd628f402441a1842206820f2c7cd111d06a65e4879916c6096c0d4879c83c31b545dc41db967a2a3459941d98daa2ee20eacb3d1689055e0ab8bb8839b2f2417f856d0b5d06ce1c181b283971a543a4876282bf1a245e4413582be0e4208fc4d70a0e083a05fc2130a86141c6fb811e816f2f2459e8b630269027605b80bf01390726286813e8363169c2dd86b6830f2efc5b181870fed06b67bd836703b506a63cc88e30919065e7328004832b169c2824193978223542f9417986ce09320bbcbc9153220120b4cbbf11c60bf20b3ca93152a225c47e415f88022a9454f840082af1d2c330415381ba240414d82f880a30654192805101ba1c4a0a5c5f908ee159a08cc18f087104565e1853b064e0b841b5859c8223046408a811081df10040a180ef0e3504be3528310825b3c54260412190622aca088cbc9124e048430840df9ada037a07ccd6d09a103c63cc8b05177225ac33588e301661aa44f040df9772360443c85da819f1b7c5c98724818f19ec7b7409f95fe1eec331409d9772050c5bd86a50dae26ec1784099960a201a01ccbc9177e00e45df822b074606e2043cfff010d023e5e38ff5060e0852046cd6d0a35021e8058683202640b40bb81790b8e0b0a039cb5f0c5501c657f8959171a01a656e82ea80bb2ee457f842b0619016678a808a80a729745dc404f82ee409c0fb4039979224ac5e48b05040d00de3cc8b050cd6238c1684023935a2e344c9401da056013a00dc1bd092900667b38bc5097600da008c9b50c69001e00389a10119001e02e8bc7167a24b45e0801b053200741428bc50072008c04a80070022006423a85d90ba6170c5a888730bda14b4015cbc3007626aa00cc07300ba2f1c5c686c480232f0c039805d178e2cf400d892d17820a645c68039004600ac5e48b4500b22f14041801f00320fc403c801d050a004421a8b57073a1ebc0b3887300a608e42ec85d3165a18ec5e6809d0b6e0fec234860a8057175446486c4804724b45e0801b178a01e401c801d050a008c5e183d7007610d42a08327054a0d2a011c023125a2f0400d8bc500f200e4039805d178e2cf45c68bc3002210d40158bd902b204f416c81ef12cd00ae01c8bc300e62f1421a892d178201745e38b8d003a01a40158bc680d310341d881ef17ce2ec2025c1911105008e4968bc1003a065401c801b179205b414c856d009601745e385d505fe16bc4308bc5167a2e341428bc3007610d42c8820503de166c5b48151123e07240a08519004500e65e2805d178e2cf45c6801b125a2f0400e8285032a00e40b88959011a18ec4db89b500f202541f8807115ee023c0438069178600ec21a88ff004e05445e5898f05ba0a4c296821710e501a6046863b00d2256402e8bc7167a2e3400d89a71455021e0348aae80e32f1401c805900d20fc400d809500e602344da863b010600744968bc1050a0a64003801f003201745e38b3d171a06545e48a630c620bec5e1803b086a2f3401382050b2201c437883db1772277c0ac83f90e0a031a038c36901f201c42f6851f0bea04bc29284f311ed01c61b480f9013a027c09783fb08ae11643064059978a020c039805d178e2cf45c6892d1782006c14c801d050a065406589ed115a10a42a486c5165618ec2ec809507e2009c1f083e3040a01c40428413129e1ebc017819701f21b0433681d907ca016437e86fb10c6062201ccbc500ba2f1c5c6801b125a2f0400e8285032a256404689b7136a2f0c01d8435010e2bdc04c8541011e00e416f870917ca14b41968b9e813301a4557408f95ba23ba043cbc5178610d400e803b011a26d44db895900ba2f1c5c6892d1782006c0ca8bc902da175404785410abe021c3598b6d15ba2962047c069155d0236039805d178e2e34362406980e601745e38b3d171a152202ec0731542017400e85a3178901760398aa1171a2f1402e8083178610d431686ef0f9d01764968bc1178a00743558959178600ec0ea843505ca0d242178385177101568158ffd009f404c04c40378c8e00d61b2805c800f07cc003401b80e62efc00d8035177e006c01b801d171a)) (q (ReplayFast.packedGroup 6 0x54415b8a111792010c2e4892f1082011c0a6813f0f9a08c2053cbb911c60adc5e18131000a28445e48481025a029c00c811508e62eec3dd8578814f2ef459e80a682672bfc5dc866b151e25b2098c80d155d04b65e28109177104a60848bb8822b2f241c98417083902a61cf8636814f2ee44718be90229029605480a7014904760b38bb8822b07e45dc410d85122ee2070c1150a1502d65c180e0811317e405a401781122f0a007c017001d04060f184ba81fb2ba408684ba81c3289456d858c81b31b545fa40cf8bfa17e40c940bf8c92196c0dd40b58902006204bcbc51696267c485408b9c8a35b46fb822d1c9e2eec05f8bbc80fb068c26e4005800a2ef2020cad715de206201ac041012d001601a800500fa2f144cd80e080fb001401a85f7179201f45dd87d117862e3c1008297178e2d2419986e308de08ba03ec035019e23745c786df115600144d687d10a922cd44ac8a31068e01f450c40599e52083c0a28058806b2e3401a4087977a021c05a866b15fe1eec5e18023084e0a94460830b147a1e0459e8add01820ff407e8923104225d44b289851382022a043c30b07ee021a060c8c10471023e454838c80a32f04028885c81172f0c5dd8add11821e0415284c5089a164a01ac0351779021e5358929010d00d601a800513360ae2044c331172100d600280350045021e18581c880fb28743b7406d864a109c2c5878115ba2f2438e851705ce2e942ca885502e22c0c3df406b92a224a4535862f064a229201ac0351779013e1028690806b00d45df8bb9000a2f045e4804f000a2f145e18163175201ac5e3404f9752013c5dd8bc3178e152c5e282e5084227f45a484bc809f2bfc4ac8a00806b2034002401b82fe006a00ec11d0242050a002c005171a26845928b3f1779006619385dc800b00145c78bb9000a0c045de4005a0162f240028bc7060e2f141b38f7b1ece35b40de801d0036130c6c08bb910f2097428084391d122ba40f1803509760d9433a8ff5009e3e94321867f1e2a3ca45de8e0901f22f045c681331cba022c0368f1d0032083481989d10f0e023c27685031c8a037a027caaf000a2f1c5dc8035009e2efc5de8bc100d72f145e1842714722f24237853b15fe175457d8be912b20b344b6816500fa1b545e1832f0a762f1421382e50f7623044e48b9b0e3a22740d986b900d6186c200407d97762e6c44e806b865e109c172869f1382068403e842e809f001400e803517922abc5dc8aff121a238c5e28bc30cd62f1c237832f025228e417886a90d460fdc372882110661eec0898bbb0d8608ba01acbc9000a2f1c1838ff51ada06f400e801b098636045dc887904ba140421c8e8915d2078c70480f91ece2f148058035178a2f245e18bc1000a2f1c0108aae806b3e945c68035171a04ca01acbbf011600b4338806d206600d2010c325012614ec237855d0bfe14cc0da841c800b00245c6800501122ef2002cbb9009e1b547d28d8110f235b400e825d00d6397473281bd0036130c28084391d122ba40f18e0901f22f141b38f671ef6402c7948bbd09762bec5f48aff12b226544ef8a3900e20d9478a86f5070a26d450e8a25177637dc33a84890372296410480050042014c56b8937127a3c7410688eb08b616e44e8840f01a6098c4c88101105a12a428184ed1602021c0f88e4500b1022e72e8e65177e036409b8bbd17121ecc124408980d62efc0168ff317860c9c5e48bb9009e1b547d28d8110f235b400e825d1cba39942ea81bd0036130c28084391d122ba40f18e0901f22f141b38f671ef6256452b899500e23c544648bbb1bee1af42a080050f420d9446783e91e3a29bc33a8203041a190c10789d1018204b4276404f80122ef45e1832f178a2f040358bbf02c601c45dd8541084e256457f8bb9147225b42088f151d1235b40de801d0036130c6c0887904ba14045748f671cba399470480f9000a191c10683671ef610e40f184bb06ca19d45e48e4501be37dc08f8f1f0f2a3dbc0d682631f062bec1668be90daa2cf42ea900b0d8a2cac00889b703722964104805315ae2b6c49b893d089623ac229845b0b722dd406981fb155204ec0988991020220b4045860904ae2c04815804f20263ff47f9808905ca11bc0b281b30c4105b620186db01e9058e2ff8bc9125e0bfc2ae869d083901ae0358bbc82672ee436a88e315fe28e448683411282277c25a8701109101ae5c6806a82532b145638a0b14722fba035ca8d167a2ee4471801d17822f145e486c514861b540ef81db17b200444db8bbb0faa199445d883710b20bfc12a83f100122eec5e48bc30aba19740d1854105ba099c02f85af00d629f2046cb870f5100765c6801c80db3c541f4401d955e2ee45e08bc517922f0c0d386d5049a2eec094824d177636046b68bb910f237dc11f81631cba2f0c722808d177a2f141b38f7b1ece3a240de817f0986084c2808ae90872078c3e580d90ce20d9433a8bbf0a82069c36a8fa51782402c5e48aff1472256452b89950dea3c544da8f1d07d208344e8826300da3ca457d8be912e2140c166820909da244c49e8b0108de14a42dc8ff30822034c7fe8aa9003904a65e3846f14ae265407d8bbf00da04ca07dcbb90daa26544da8959147222dc0dc89df144a287457f866b11c601cc46b883d06ea1d3438184b50a12) (q (ReplayFast.packedGroup 6 0x22d45e087d10be100c65dc803110da2ef2018cbb901c62f145dd8bbd177e2f0410d801704a601f40d1803100be2eec5e1807d002e2f040718bc5177e0e1c0d18aeb0866086c19385410aaa0654299856317a60d8c21f405f80022f1c5df8a91178a0e1c2e6874703ca2e3400b8bc3064e2eec2a08959147219ac4ca831f058a1f64467814d0faa0eac41e814107b20a7c02f82708063005c5e081a315222bac5e1843304360c9c1c385cd0a8200c4221882b084e036c06e83d90aaa06540c0877910de05d40508751062227bc38b803f069901f6000807d160a1f444ac875480fb038c5e28bbf002e2f041298bbd00022f1c59e8a9117862c1431981e5024a0cbc03e8bb8824b038c5e28bbf002e2f041298bc7177a2eec59e8a91021204a45dc410783ca01f205fcbb9002e068c5e18541084e240402b841102d901f65c68959177a2fa44b889df14721bd44ca8125096a06e452c884b164202fc38687070312041c25b807c82532ef400081e5171a18cc4ac8be913be28e437a84b50372212c05f870d0e0e0624083814301d104264ac8bbf002e2f042fc81a31522000458283870b9a2f0c2a08bb9084e2fa457d8971147219ac166841102da0bb420c83dd03ea02840b98aaa81c704245dc4093800202bc4dc400b8322002a043c78100022b743dd80c110ed005e00b8bbc804b1f341fb8af2802f005c3e88017172e00044ac8ba2802f021c00b8aaf09960092043cbbb00022abc01286ad090e25843dd8af90349005e0438bc700022abc0ee802517822e345e180e30f2e005c0494121870e1b545e181cb0d960fcc34683ba80b3000457b879911c61eec5f486f708b9000e5e1854b05ca0e1c5dc800100061d2c32f8843010a09141f882b1092214d2026cbc31776152c5dc86d500061d2c4218121069e021402c81cf029e0132048cbb90daa28e40ab895900022bdc252822b0f3225ac37b866b11c61f5435486c711ae204c048874f099a25fc5ac812b117e029c41d412397721b5451c815700022bdc1c38bc3017611b40bb8a8b0802072c35188d707e618943338627077504560a184010429035e5e38001167a117c43b40938bf6024c420409d977e099c0b08241047500965e08001155e077401285fb1732038a012c025171a0272068c78f0222050a012cbbf155e00040ee8bbb01a204545e0829904361d141f381e1155e26b45c68bc30a9600040ee8087177228d400c891d004a2abc06b8bb8804b24ec4b280250d622d040df84c8822b2f1c0008aaf171a2d02089c00117862bdc1ac8ad10b3904161f381c5038e0d2a07bc92516620fb411a40d1971a000406887bb048d03460688bb8809f00043b38b4f08ca000457c804f08022ebc4c1876081c7000433782470f9a250a068cb8d155e28d45e180870daa26b448e80010cde0c2c5b0801917822efc0ee821b17762be406980d71276257c4b287cd03ca0a2c5718bc70966054426784e90b32009409680d081af2f0400081dd0bf6021c1c78b8d0d5e2efc10d8bc30b9a20ac06e80db0d4e2d045e340d397721d2409740c788fa0e7c43f409d80022be45734091925625bc07b408d9e52031a043cbb902122f1203ec895028501b65f6881080d71d2c091405994421c6438b88c7074d01462358c6103d9013e498866b147a23342bb829f11d6234c18d841480332cfc0008b8d139d00167948bc31ada0164046838a800300140008019177217e40484049977a23042504021977a1a54074843080332ee400c886d1779006602480230002013c5e48005090200845df8bc10436172c5e18047178e014400c8071177501460278005179200042408021177e2f041c387f50b56086c2e58047178e06c40248b8d17721b545e18be915f62bfc03889591472277c4ca82cd022608245dd86f5070a287448981b914b224dc49e81a312fa014c56b845b0b720a7c069826b132210bc1bd8b5d145101265dc8bbd10da2f240028001090200845df804f0b962ef41c78bc3084e2f0412187f5178e10140288019177615ec02487bb1182123c432803f0c2a01b41b8876c80a32f240028001090200845df804f177a2ee45e0805106160e3c3fa85ab04862f1c10d81b117860cbc043809d15fe19ac51c8bbb034601f40cc897d00d62d744ac8afb0f5a2934166837b053e0c8c16e827b01c606fc45c405180422efc0028bc11792013c1218bc700022f0c5dc816300a201c45dd405189020e3c5e087f50b56086c0d885cb034601f44be85530ab62fcc21e404f82522f12024c20515ba128c5a64001955e2ef45e4800500422efc08a87d11782086c01185fb009e2f1c1218bc5167e1f543e6826f0d361eec5dd8bb9147a19ac03587d7043a2bfc5e1830b037202741fb8001009224a430c832500a2054c1b9812d0bae2704082843701ad04560118bb9177a2f240028021177e013c5e3811502122f1208ac2430ae5038e5df8bb912ba2bfc51e866b12022564535896d124604b417880e301420452096c29f11b61d1208ac299046502763e68b13037101ae05e809c809f2ee402781091789013e5dc8bbd061604540118bc3084e2e344ac806b009e254208ac071177502d65dd8add0f7628b2053cb47016900860108b8d01f500860538bc7056e04c40968bc9178600845dc80a7177a2dbc0028bc3025a04c45e385ad044e) (ReplayFast.packedGroup 6 0x2c140d185410daa28e43358a57132a009431d86d10faa0c0c5bc8b310c2a143c1f883ef13860b7a018c0170002000c5c688e1178e0794038895917860c9c58281a3167a15045dc86d5147219ac4368bf5004a053436887d5060619245bc86150a1e0b34492820505b20d741ac880f0f5e10040a1840312fa0c440b8829f01420b7c58b84fb050e2c6a012cb3d16650016002800e80372ef40268000801f000c5de8bc71772000451c86d5171a25640f289df116e003c5128a1d004a010446988eb0629001600287cb00663d9c7bd8bc506ce35b40de8e45031e2f0c00b8d81177221e400d87b100062ef45e38001160a19ac05980491d1203f45938ae9065e0e0c2138a391fe639745df854112b200845f48afb12e237dc1668f15082215640cb81f300de179c12780470832120c804800100062e3478a8bc3002e2ee457d82cd17d225645e38b050cd602cc0248e890daa0cbc1c18a391e520d9c7bd8a4101ee07d424184d702e6023409984011f0606b4401880911a623ac18880311242028412b8adb07ba18242ec838b17b62bf418d4047800600040f28b8d05322ee433586d5167a005c5e185410f0a206c5a880a7134e0ab45998b5b02da1f541818046800b00cc7b38f7b178a0d9c6b681bd1c8a04640c78bc3002e36045dc887900361ec472e875d01be079c0808b271c1203e433586d5065e0e0c2138a3900022c140d18bbd00062f1c59e8ff3177e15045c6886d12b200845f48afb1d1225c46fb808b059a3c54208811f0c8e0014046820d0c123e0c0d6824f04ae00c4804892f0baa2a040b68b51053e09cc05f8419028e07d2026c3190c9a2e544cb40498daa2e4c45a86731351011e46989d280672e340018bbd167e2684592403196022f1c7f983b300a900860008319178e2b7457c87bb171a021c2be8818801f2e345dc86d512b226544ef89410dea26d45f04003802e000c4968bc1001e2f0c0a58021177200c410d8059177d00c65e18017177a24b45e0800f177228e436a85f908ee000429d8af70042230401880330af60e1c129854f0b6a194c5df85d9030e055c3e1812108aa050a019cbc5150900c65dc8a390daa005c5de88c10bf201245e282530a9e2efc0ab80b6801f003c0108bbd178e2cf454d8695174a02d2007c003125a00845dc800f17862f1c00b8bc10bf2088c11085bf04362efc36a8a3902ae00c2007c021001e2ee436a8a3902ae2ef45e3878111822b7406b4031977a23040008af7017600c4236835480632ee436a8a3902ae230400080a7012624ac18983c5023a2874365400f80062ef4496802117722f1c00b8bc10bf22f0c5df829910ea0704007803105260554138816f1786005c1938781000202bc319803280632f1c5de8003125a2efc59e8bb900620082019c4c50f3500c636a8bc70f02230400b8bc10bf2000456e8ba5129e166c1028a99020a100434687170d962762010c003177a24b40108031008e2f045e18017029617344ac85c9150a00ca023cbbd004217345df800113462f12019cbb914722efc0008b8d030e20a40264031804217345df8001178e17242ec8af702ee228401940218006005c4968bc100622f0c010814b177602240238001178e2ef45dc86d515f201aa023c01717862ef4001892d178200840a58bc7006206bc5dc800115f22f1431e8b4b0d36025c00b8bc3177615040008799151a06e4471884b139a00fc066806d033d008600b8bc3125a2f04010805f066a0cb411b8047178a28844d08a4b1771017e00b8bbd000624b45e085f917862eec2a08001004211dc57b80310d26017c5428b63171a01f45de8003125a2f0400b85f9171a00045b182530d262f0c5dc80d9024501f6329845511f2013202fc00113462f12026c38717862ee436a8a3917ea055c1dd814307e6072a010cbbd009a000457b8bc7167a2f1c5e18017065e2ee40ec8020809b00c45e18003125a005c5dd8541178217e43c88bc700022bdc05d805f00672ee4471810c806324b45e08bbf0062005c1298bea80632ef45e1801700620c9c5dc8001160a0cbc5e38b3d15220082018c017000624b45e085f9177e086c5f5838717760f9c1438299178600c4263815b0e8e027447082dd00660f64138809b02c21812018cbbb178e2fac5de892d167a2a44084812917710086000866b0166041c5de4003800600840008037177100865de833f002e000c5df85cd043600845e38047178a2a12010cbbf0f762ef4460801700022b743c080c100422ef40188bb880432f141298b3d0b361b1c5de8695086222340008bb90daa1b2c0108a3b0e5d00c65a58a210f762b74060800115f2230402886d50d2e06aa001c04d177a00c403e8bbb178e000457c85c90b9a17643cc8bb90daa238c523809113d2181c12d8729059a000a048cbc5150901f60008bbd00622be402685c90b9a17643cc860f17b62ee40008a990236129436a88e3148e1004363865f14e60354417872f0e2d01365de80310ff6005c5de8031019e2f0c03e8327177600040488bc708ee2be406387991782068c04480db070e16b4129836116c62ee4019815f148e238c0c3804d0285036e5de8031178a268c000406b9772238c10381a9059a210c0358085160d02460188bbd012201f6018800101e1017e3668b1902ed00c600b8bbd006217e42fe8bc10dbe)))) (q (q (ReplayFast.packedGroup 6 0x2f145c68079003226d410481b9126e127448b86170206126c16e85290a421a1c149401992b2251a00bcbbb000601c45e340039772008c557800313421ed4510804480072f0c0018327178a00945e18bc505ca10d429d8003000e1eec00b8019178614ec42b8435064e2e3403c802d0b0a0cec007809d0d8602c200ccbbf003205a2012c9491775006615d843516661a2c0ed83c101060af200bc6151091000e0118aaf171a28e400189a113b9000e5e1802517862f1429d80070cd6295c4ac8aff17d22e343dd89cb10ae005c5df88e3013e11b400c8a4d102a1f843f180030e6500965e282e50a76256457f897114ae2eec0ce89bd0076053c35883350526018403f8027088e2a1a00bcbc30a76001c5c6885705ca295c4ac80790a7e019c5e48319002e022c298832d004a0a4a033cbc30a76001c5c6885700f214fc1728afb059a295c4ac80af125e175403387af027a0a3c0ac814902d61f7c045851f0c51019e5e1853b000e2e3442b80790a7e01c419582e512b22bfc4b88afb059a295c49785d50f5e04f40ac814902d6022c314852110e2029a00cc4350032019c29f40178a762c1418c84350cd602cc422887b0b0a00f400b895b058a2c943618b3d01630f0404188f2815f01e449788a8815326745dc40a7978e1d5c27b8b5c812328e43358af11122249404840a3947219ac3198091908a0242045c6f5147219ac04582ab15e202f424d8845002e00f43b640a18daa238c0ea89af01e9027618c82c5164902665dc88e30ad61e3416889451025025e18f87110e16160454d87c68127268415c4091855602642b5408b947201bc578875e810f086c23b87df1152291403e40818e42177a03ec39f05b6178a037ca390cd60c64582846b0ed602cc4b98887066d01b65aa87f880d710ec2a385e903d1017e5e385ad11e61bcc4d9401b92b2006a010ce5d177e38245dd8df5004229b423f40598fae09d40dc40558c9a1b640c140538a76215c4a4832d09e9014619680a880632efc2fc8007050a068c01887a50565013e5dc8a3915fe1bc44f387d500a5013657f8bbf1772238c064866b01660d0442c4049977228e45864031977e1e640a1846d177200c45df4047977e1d0c4718bb88083238c0fe40338f762be4028403191c60d12010c3f51c122eec6fa854314da2ac200dc6f102fa2ee200cc46f0da5005e37a813f0ebe19a2001c3c1074a133a000c001002e077400140178002000c00b84ff1771005e00c801704a6006c5e3800309962ef200dc00300022f1c00d8bbf04362d845de8bb90daa00844ac800314622ee406984b7009d006e5e38bc30036005c04480711775008646280a68037000400186af177100665de800300322f12007c319167a2b745ec8656800b2cf40f288491665000e0188bb90006003c5e18033171a1b545fa8bbd000a2eec00d8bbf015e25641528001002e0c9c18c87bb00420b140898b8508f22dfc4ca83570bfe10740fa81b508f6085c0ae403380062ef45508bc480630cfc5de40258f5e057200dc001015e09a2007cbb9177a00040028bbb063219341628b050cd602cc018800f1786000c0028bbb00022c1433580b300362f1c17280170a762ef43268319027e1a3c01f86d5058a23041978427004a0e6c4e48a2513ea27dc4128971164a2cd43984031971a173a012c01717860cbc21389c9059e2ee2007c003000a2eec5e2864d13aa2ef459f8b32800b2ef419f80050006003c5de800103aa2f1c5dc86d51472238c4668025002e14f45c680fa804b00040128799160a2d8c5a28b390e9e1d34000830f0269009647282ae801f2e3400280fb001e00c45e3400f800a000400181d51779001600b8033178a003c0018005171a2ef4000833f0bfe009418c864d008e0b144a38a39177100960198bc5177e003c0128017177a00145c6833f0bfe17b42fa8bb917861b5400b81a311c20b940208bf507d60fbc1588081029e07fc14081d0808f000418c8955193a1b64023402580062ef40198bc5000a003c00b833f0bfe0092023c0171786150400083190c9a0b1425a8947123a055459289650d3e237c29f81c2804b00045828bb90cd602cc01f8a390daa2e3400b8bc30a5a25645fa89df12e21bd446f86c9144a28740dc898d07561dc409988d30629003e5de8bc7000a2e345df8033178a005c296833f0bea17fc00780251771003e00b80050bfe003a012c959067e00040f280171786150436a89950dea00944da884b06b21c52020cbc3002e0c9c5fa89950d9218ec1ab83590c2500fe5ad8316800b2ef419f8033178a00145df803f17720004582866b0daa2e345e18bf5002e11e4079832709b2068c000869f0d921ebc1ae835706de0dcc1ac897d14aa134c04d8389166213ec0c080a30fb500fe4ac8003171a00045828bbd067e00145dc86d5147225c457880310dea0ba452c8a25024e00fc4ac800300022e3452c8127143a28945dc88d311d60c5201fc2af0c062502018c003177225640008b0512e21b545c68033178a2f0c5fa8a3915e22fa41728017177a0cfc0d18541065e1c744fe86c9007e1d6c4c68989055a00c42028b3909aa2f740b9813280632ef442486d5171a005c5e1854116662c9405889f30ee203bc08a4005800a2ef45df8033178a00c2012c01711c2000c00081e500e225645c68bc3064e) (q (ReplayFast.packedGroup 6 0x82a006c007177600544ac800d006e2ee2006c015177e2bfc5dd87bb001a00d40d2400d802e2abc0158bb91776007c00a8a39177e01c45e380070632000c57f8023124a2bc43dd80a3171a003c14f8ad51786021c00681550fd6212a01ac21b042e08640018343006a000c0038aff0f76032c214868517721e7c0388b8d007e0ab433583cd178e2b545c28adf0e6100d639f8bc4805700ac51c8bb880572ee400f802b002a001c57f80231776007c3dd8a7f0af20ea414f8b8d001a1f8456a402b971a2684591402391222ee200fc015178a2efc5dd801f16a62eea00fc0031772032c51c800706322244166801f00ae024200fc079070614c429588a900e218e200bc015161e2ee200ac00715fe2eec3dd8003002a008c4ac801704360884111802b1785005e5e48bbb002a000c00f8071178e153c49f8405002d00ae1cc80cb10d202145dc88e30cd61b942208b190309006657f8bb9121a0062011c015003e2eec5df8023178a2cfc00bcbc51342000c0658959000e2bfc3dd8bb905da19ac51c80170dc9008e5e487bb15fe086c00180cb0056011401840159772008c5dd80070f7619ac47186e915fe000c51c89590dca039c00a89f911862ce456f817a80472eec0118003177e108401a40458a4214a44b28685018a2ee4042885b0d0d00d65dd801f177e00c45e28b8d147d00c65e485d5000e2bfc3dd8003019610a41c1868510a22ee4222807115f6003c5e382cd06d211bc1958283176a03b43b48bd303022444052822500ad00968058bc9178e3fd41838024805725641218451178d007e5dd801f004500963c381d680472bfc3dd89590349007e0038aff17761eec00f8bbf0cc62efc291852b000e2ee45f48afb11c6050c16685790c3a05bc445401f9786006e5e485d500061be429185310a5606dc0038aff0f76032c216885108462ee40078071088a2bec5e382cd0c6e2ed42e086290f5e1e9c0b78279053e15e200ccbb90eb202a43358a090595005e5dc866b009227e42f04015977219ac471888100921a8c1cb80e5141628142ba810b00e61d4c1774013977219ac4718881072e0394351861d0bd62d7c036400f8f6e2ee43aa86ed140e1c9a006cb3f000e0c645dc8b050cd602cc422800301961e4c519806f01d21a62002c33d00ed000e001886d1771000e4ac800d000a000c5c6800f13422a9c5df8013000a003c5c68b3f139d004e5c68aaf003617e4128400f802a2f1c5e1800d0a9600ec142800500062f1421a85ad05ca0f2c0078023070e12ac557829308ee289c01a8408801f2be45c68a01086a2f44029400d92b2003c00b8015178e001c0028af917862e345dd87bb15a20c64001806b05d6280456c8adf064e11dc1258019167e26845538bbf1772086c0228659143600343f68845141a004c05580ad11da1cdc39a827e80272efc19387bb109604fc01e80cd0fca1b8414a83a906de0dc41b6829f02de08a4212400d978e2efc12985cd04362ee4063801f001a004c06183a100f6026c37f890701c2062c01282050bca27944f18bdd0a5d00965e38477177e086c2fc83a10b4a0c9c035853709de018c1b6829d04e1007e10d8477064e17e406388a90fbe269414f852f02e203840ae8339119500665e38bc5086a0a942d6838707fd003e0028b61002e00545e38af917862e345dd87bb15a20c64001800f12ca258c4b086dd11da05545e28405086a0a9402f8889003e20d2007c005171a003c59f89ce801f000c00a8bc7000a2e345dd800715f2280423b8bc3002e0c9c5b087bb15a22f140078435054a194c32a8b850c2a04440b88bb906e60f3c29780d1127631840404017800e00144ac804d000600545e3800517761eec5c68bcf0c66256418c825300aa2f1200ac019155e005c5dd8015000a000c5c68bc30bf2068c044848b004a00c45e180030bf2005c5dd801503462bac10d8541064e122c299856308660e1c0ca802a80632f145424025977e01d45b1821102be2f1402387d505ee00c200cc005171a2d0200bc00515f22e344ac8068802b001c00281e500062e344ac807117760a1400a8aaf0bf2068c026821b04a209ec14f804e802b00145c68b40800b00140118aae800b2f240018bc3000a02245dd801500e22f1a00acbc9000a15745e18327000612042fc853b071a06dc0da8015011e087c1ed84f1149e0a84136807b0932099c2774015873e0b6c00a400f978a0e4c2fc808f072a12aa002ca8517862f240078005178e00ec59e854112b2025c5dc4005801e2f0c01d8bc5086a000c00283350d61003e5dd8bc300e22f1c29d8bc5000617e442b80511081001624085f917722bec166807d1081000e0118009171a024c5c68003178e005c0078bc317760a140d181d5177e2f1400281ef00c100160018bc7002e2e340f28bb915f624ac00288450e1e277a00bc02300122a845e18bc5002e068c1428bc900062f1c59e8023171a2ee400c802517920bfc2ea807917860c9c2a0828511e2081415289bd07ae05443a380950cfa13ec55d89c4804b2efc0ed8a430dde1994012806080332ee400b81a31786150401d828500062f1c59e8023171a001c5f48afb15fe256451c866b0dea25c400c8bbf03b61bac04c4061864e00ec47088f1054a0b7a012c3f1014100662a08bc700e226f40a882850346019401d82cd15fe) (ReplayFast.packedGroup 4 0x1fcc358894d040a0f52006c00d000e2bfc00180cb0e7a25643aa400d8006032c0028bbf0e7a2bfc4ac8251171a2b2a005cbbf00162ee40028003155e21b4585400b83ee2f1a002c0051776003400387bb00822ee2002c007177600340028033177100165e48bbf000a086c5dd800d103e1eec00180cb15fe1ef43c9877d178e090c5e289a1084200345dd87bb0006032c10d8bc3103e2bfc3de87930c3600f40f583b10efa2f1c21683b5069500165dd88c100162efc5dd8005000625643dd8aff08a22f1c56783b1178610844d0800d085a186c01e83b5069500160018bc3085a002c5df800d1776032c00a802d000a003c5e38c2500b61df200acbbb001a207c3dd801b15fe1ef458e873f0fbd003e5e4855d00062efc0038bbb001a207c3dd800f156e2b7439f85d5178e118c23784db177205bc1d4400f977600343bd881f0f76066a005c007177637d40c688171c12012c72e8bbf001a02e400587bb0a86000c5e28f67001e0d9c5dc8d8115fe29b407f83d31d1239140f184bb00422ae432384d70cee02340bc8003178a003c4ac8aff1e520d9c1c184291ece00340b98bbb0f762f0c78a82a5004e0dfc1c5863f04c2098c00a8003001e006c1978030802b1144012400d801a000c0658bc3047a20ac5e28b8d13422cfc592400f8842))) (q (ReplayFast.packedGroup 3 0x2c00387d112b22bfc3aa400b800600345df800700160064557400b800e00345dc80390cd62efc471800b15fe00141428003019612040d187ff0b2e256451c897312ee0b3408b800f0f762af41a0804d00b206e4017810f008619f45e381510efe227c0e985130eca0072007cbb90cd62bfc4b98977022e2efc47188150f161b94095846d01ca03ac00986a30bd62df459c82d302722b52006c0030196002c002821b12b21cf41288b8d15fe2b2a005c00b178a2e3451f400b801a00240028bc30076000c216800b0196001c19788df173a2f1c5c6801100b90036014800b8016001416b800d177e000c5e1842d0076) (q (ReplayFast.packedGroup 2 0xe00389a10006001c0028b8d0bf60ae2003c003000e00142ff8008800f000c5e28007000a17ec5c68ba9178e107c4a4400795fe000c00285ff171a2eec3dd8959159500160018005000e08f45e14005800e00140018bc300160c945e289a1171a1a845e3854b076a2532005c0030196001c4158bc2800f) (ReplayFast.packedGroup 0 0x177a0cfc0018001067d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080408009000000480002000000000000000008000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080408009000000480002000000000000000008000000010000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080408009000000480002000000000000000008000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 87, 157, 175, 178, 204, 207, 219, 226, 235, 243] 0x8080408009000000480002000000000000000008000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
