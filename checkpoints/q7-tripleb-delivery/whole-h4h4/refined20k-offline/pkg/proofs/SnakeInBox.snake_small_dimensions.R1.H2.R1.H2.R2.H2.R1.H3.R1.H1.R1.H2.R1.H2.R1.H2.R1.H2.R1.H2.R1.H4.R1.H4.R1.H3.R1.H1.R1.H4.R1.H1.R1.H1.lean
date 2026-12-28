import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722644b889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c678cb)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xd618c2582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x102a03) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc53827) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3946686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x20220438841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11f80e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17e2dc578a7)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2344580d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11e80c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x72064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c4778e9)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe35bf37c)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd5da4346)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758723e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe25bd24e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc778df)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b839) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x14227448821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd259d338)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043e871) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbbd702de)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436869) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2a4538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcad8e240)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x103145) (leaf 0x1da394668c5)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c1380)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422644a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6584f)) (.fork (leaf 0x104169) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13583a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba372)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1151c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x110619268))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x17a2ec4e89b)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe3dc037e)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba35469855)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca29451825) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1141d9)) (.fork (leaf 0xf21d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x16629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc4581300)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x17a2d4568a5)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d638c6586b)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0xf21dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c668cb)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742d855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1161f7)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac678cb)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x116a2b)) (.fork (leaf 0x104a07) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a62cc49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x73066)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb956b236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4c821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61b435863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758730c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac578ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043e841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc3d802fe)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be36c4f89b)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d636c678cb)) (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434851) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x128820)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0xf61ac2582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e638c698b3)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0x107169) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x10216d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043e879) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc357f23c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ba36c4e89b)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xba56d236)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b452825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1422741081d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe45c124e)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d639471863)) (.fork (leaf 0x2022043f87d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x114a27)) (.fork (leaf 0x15e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434859) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde19c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4d82302)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394568a5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668cb)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86414543238dae262a190c619126e241a18fc87310ea290218eca2b0fb60ba218dc80b13c6257a18cc28f14550a2e1458a2a862f26a44148982862b1fa43d84313914e06c217ec343153e0cfa17dc6b714610a5651582cb05290be614a8a2a85ef138451a42f58bd228ba179c16b08890bbe4f489ce85db28ac150820d05210bae0dd86a70dba1a82174c1ff05290b9e14a8a95051d0b964e98a3485c721dc43881b485c3197451242df885a0b7628584dc85b3237c16c42db86f60df40d742d991c606d216bc12d025e06ca16ac50d09b90b4e26e82d186ee0dd40d742cd91162422163cec31da509061208d328583090469842bd848234ba15dc2411a5907960f28c48856f079462342b383ca3112157c1e518850aae0f28c4083fb07f461d42a983fa30e2153c1fd186d0a960fe8c34853b07f46194215842a307214cc21518350a0e10a8c1884ff085460b427b842a305213bc00b181909ce1138bb684df089c5da426b844e2eca134c2271761099e0fc8b94842f085c5c24265842e2e0a110c22116ed08a61108b7483eb2d9c11481f516b109861148b5484b7288c408416f944205ba02aca2100a9095e4828b011211093e1b881ae84971284123c30f0675020e04181ae848b06e42ee88950ba9090669380011a5108fe3c6878f0f221e4c0da8881110a290211ec893145d08ee4aa8957036108e65c68b8f0447179c51740a98bf602a45144215982206ec60941fd985e30c40b6c6c1145205b451941f7983e29f461041f1989631340cec19d0db2289a0f2cc3d037e30fa0eccbfd17f62f4453b8bd28227044c5f3400b80162fdc5f381dd001608941138bf703b22e9c5db8bc90016089c0fc8bf703b22fe45ef8be117a22f4c5e28bb504722e920eecbbb14e62ef20eccbe7173a299c5cf400b847607941138bb9044a2eac1118b9b042e2e2c10a81dd03e207dc0fe81d900163b447678b1a8017002c59441d983b22cda0fec1fd168107de0fb8b4e83e307c45af41dd83ba2dba10ac21516f90796113822503f2085c1108bcd179e2ef45db8ba717522e7c5cb8b8516ee08f40fa81e516ae2d645a98b4701c62d1211ecb670cce2d8a11dc227044a07e45f18be517a22f4c1168bc9176e2ea411ccb95171a297c5c7422d97a62f445dd8a6f177908a61148b43036e2d12114c1e5168d089e5d681bd175d08960fc8223173107e6112822703f207d40f28b6916d62d8c5ab8b5916a62d1c06f8b44844f08845bc4225842e2e1a111c223044208545bd4223842e2e22110cb7100062dca10bcb7f03722e0210ac1dd03f22db20eec1f103ba2d720f8c1f703e22d320fbc1fd03ee2cfa0fec1fd042a3b3c7668b18842b002c59341fd83b22cd20fcc1dd03ea2d6a0eec1f103ba2d2a0f8c1f703e22cf20fbc1f703f23b347658b1683f3002c59241f783b22cca0fac1dd03ca2d220eec1f103ba2cea0f8c1f103ea3b2c7648b1483eb002c59141f183b22cc20f2c1dd167207940f88ec71d8a2c420f8c00b163d07960ec8b2c83bb07740f28ec91d8e2c4a0f2c00b1641077659781d994422caa005ca1d163900260048abf0015075e0048abd001507560048abb001507460048ab90015072e0048ab10015001e0048a9b001500160028a51000d06fe0028a4f000d06f60028a4d000d000e0028a4b000d00060008a49000506ee0008a47000506e60008a45000506de0008a43000506d65118a1f147906ce5108a1d147506c650f8a23147106be50e8a21146d06a650b800a834728440054189940e002a0c3ca05001506164d9800a8307251c00541819046001a0bfc821000d05f640f800682f7205c00341798ff2002a0bbc6cf000d05d6366800682e71b2c00341658d92001a0b0c6c7000d057e362800682a71b0c003414f8d3e000a0a6c69d0005052e30680068293182400341418c0a001a09fc603000d04ee2ff8006827317f400341378ba6000a095c5d10005048e2e680028243172c001411d8b92000a08bc5c7000504562e180068207170400341018b7e001a07fc5bd000d03f62dd800681f716e400340f98b6e001a07bc5b3000d03d62d8800681e7160c00140f18b02000a071c57f0005037e2be80028187001c2bd80048183001c2ba8004817f001c2b98004817b001c2b880048177000c2b780008173000c2b68000816f000c2b58000816b000c2b480008167000c2b380008163000c2b28000815f147c00440ad89720022055c325000902761918004812f0c840024095863a0012049c2ef000102461768000811b060c002408b82fe0012044c17b000902160bc80048107053c000407b8292000203cc0c3000901de060800480eb02fc0024073817a0012038c0bb000901be05c800480db02dc002406b816a0012034c0b30009019e058800480cb01e4000406380e60002030c0710001017e036800480bb01ac002405b80ce001202cc0610009012e02f800480930174002404580b6001201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x33c6028bfb0d0a2ff2110ca25026a2f9c5f58bd7044207765dd86351779033e22e826b17ce07741358be708ee1174067822117b22efc13483db04720994114840b04c22d4452a8b5288ef09ac5f3845d144a2f4c5eb80cf044107765e88bd703ba0882067cbbb019e2ef223ac1ff058a0a5a0e0c1c1144d11b61958331035d11ae5198513146605ac112446992062bf4484446798fe1cfc640431b863628c2232c98715fe25fa205c40b16c909ae1358bee874f0e9c74b4463874e3a5222ec26b17e108e611c8b9087b70f6c5d04457945e202c49388bc88a339e473d84af146511265178409145a10fe40588c48877333c3ca8cd088672114196890488571fa42d0873288531d140fd81b5000a06ca213cd0d0592342a212ccdd19be333c6688cc3152e32ea211cd9710f23662210c77f1451106e3f487ac883318c43d64417861e113a208c1690fca28a216ec2dd1469103e289824c881b163c428435d8dba1b940d842c98fd628ac16487f114510bee51582a30519087610f821d035d09de2fc866e84df0d7451a426783360a32081ca2d01f6040c427422d8dea1bdc0d84227889228ca112c4ad075908560db858483fb1bc437481b082b7056c17d8a2683f328b4414899310b107de44a8891036107964c9894f0769044e6cb83571b3103be4838b051205002e0fb840d03ca07f410b8c2d042a09bc133800b03f208941138c0d17f6303c5dd822d02262ef45dd8bfd17f62e345c780ef0c762892089cb951752044c5de8bfd0cc62e7a089cbb7174a2ed45e58bdf02262fca133c267178a09dc0ec8bda84df09dc0ec826f17be2fd40058c0e881b07c462b41f798d631a42068c5903ee316a206c21718520aa415b829983e2315210bc299081a09ac5fa821704de2f82206cc0b04d62fbc5f38c0917fa29e45fd426b842e2f745ed822d044307d45e0421783ea099c5e341f584d6103420782170442102c0fa440f84722e4a206c3db1745102e5b185af16c1001e68c80071a3510166a980051aa9100e6b088451ac50fce70a841f1c2d0fae5168a311ce6268473843a794623a4c1d38e9087c33acc0eb8eb484e73aec0048ebc84df099c5e5827307b608945d3426784de0f8411c826687c30f6c5d24239971a08e4512808f171d07c662581f114561be462643df9a8e28cc1888d44849b093451443dd862606c441b890287b72e740548b9e87a328b4419891d0b1a21421e7c30906560bc21e6c987160626021e5c6150b1616121e4c94310290ee60b680a90ef6093208ac72f02a604540da413f827e052c3384253917628ba0a9c72b02a61cba042ca290a26094c5148085013e06ca129ca2902c6094a127c36d049d08c603c807304610ed64c08aeb13110ece1d38a308763138c51a43af8fd219ba1d6c30f08890eae4a5894d03610ea63858a26833b06743718a2a874f279c27a8a34874b19cc09d83a38cfe06d20e3ca270322289c0ac81e7038d0e8612e8159046d0e7e0b4824c8347080c03e4183907220fc0d84179830605e40d18a40873b034406a81ae873710f421d81ae8733107c1a2439790fe22240da4395945e202c489889313c60e421c9ca2f11822bec461413b8ce604ec3374391917a28ba1c7c95f1461094e12e8254810b09341298085071b097c0d9436391ce23a40da4359932620bc4c043418462296c11a433f94560b2c19bc18d05cd0c5e2278a8108910c4e4548312807714ec1b187c5145500e63b18761004f20b40d840258076289c516805b0056009419b83170072289401d8a2706b2009419b8027145a016c015834108ee0cfa18bc31705fa28ca1c4c8a7105a24121acca2b0f8a0d621c3c619121d0e1630f88a912090e0651587e70eca1eca1acca2b0da6185c3f487b0866f28b401c8387144900f61bc836f0c320e02013c025066e00ac02d8a3305fa26a4012802b00b60cdc51982fd0076289c2d6802714521fb401e87370d7a1b5c39a403d804a0cdc015805b14660bf42d68a2d0076289c4cc802714521fb401c8a25123a00f41c683590c7a24dc413838507110d6601c8a250076289c012802b007a016c19b8a3305fa28b44cc891d06b219f430c865e87130b8c4294027804a0cdc015805b004e0bf45194351990a326a18ecccf04c63342013c039007a009c5128a2d123a00a401d8a27063a26641c486d706a10e365128a2d123a0e221c5c8c5145d0e265168a25104e1864429865b0cfa0b8a19bca2d0072289420f8413123a186419b433393ea0cca146c28d14550e1e30c841f0826247419b41d19d020744741431d8f8a1f6c18e838314550c8648e8320870b04e40a0867a87072a4c146432594560b0c1924381904e242a1bfc7c514560b0c18e436b9b7637320e5ce210396388a1b4c9a913150d8674e836086cf10b426e43658f1228a2190c82706410d8e29d8a2b0c2e1b4c18a41d583aa3a9a1b0c1d51d490d7e418885086bb139c54884dc86b70d6c33a428f94560a3c547828a86b72b1c33b4355944e1f141aa4359945a0b8c414885286ab1b841a84353901a28c21a8ca270e160594384434f8c2617521a5c20509c50d2639c873d1481075675081d51d450c5e4cc86d7062d0d0629f891d104e0c8219ac5ad06690ce63b7876d03610cde4188906866b1fa430b866e866727ec52043278ed61da40d843259456)) (q (ReplayFast.packedGroup 6 0x137a2e2c17702c2137a2e1c679159e19ca2e0ca2d132616fe40580ff891a03fc25c45bd945e202c4f883908b7728b42cb899f091916e636b86f305f6289a2cac7c50b2916de51785e30ad916d6512867d0bbe0b822d9ca2f13e2115a2d8c0d301ae06ba2d4c1b10b0608522d2c6b312ea11fa2cec5090a2a120a2cdc7bf0b2b1b4c3db4593944a01040a181088b23061c5204147946a14341374145828e051451f458793c628d41d982050761130e1358ae5098516162c682148b071bac37381b08b0302a4053866e8aff105406683fe8afb0b0c14b457b8dbe1b6c0d845798b1e08522bbc959146a10e621c8a328aeb25241378509146515860ab816702a1156651280d30ac10dc61b880d30ab115ce37689a912fd15c6514825f013e09422b7ca2f0bba27c42b6ca2f1016151a2b5ca310926129c40386b3036915a640084cc8acf1efc37087b68acb279423c4223844628920c7c03f01ae063c01b4563861a0bc22b0ca25055a02040834193831a064c13542b985460ae4261455f886e10d40d7455d83ce07ac0d9455b85860a8c0c68296862f0c5c5194559814a068e04081a28aaf28d44f1894908f1155631484588aa7249c5174551922628ba2a7c95112a606c22a6c91f1459152e4898a2c8a9337cc6ec8dbd1b8d151e517891307211516519851302d211122a1cd731b0d09966b98d8c84830994120454199aa33aa29bccd519e114d61ef8cbe892f32a465f446399523312155c2ab193507c60f88c768853317c63b440598be31c2201c3eb080a33b21f5c3e10806335a1f0c3df07d633021efc3df07c232aa1efc2ab07be3272155c29d0556321a14ec1f1053a31ca0f8c27b03e231821edc74103e610a21d3c9af1025015e2a18056858f150424b41f583ea118a11cc1f517d608e41ed8c0284f707d413d82c717d907460e883a687e70fcc1d3452f9ca63992296ce551cc514ae7298e628a4b38dc72242bb9c0a0aea291cde11bed14866f18df48a3f37846fa451d9b2636a228dcd951b5114666ca8daa8a2f0abc6bf400799ee001a288ccf9000d143e6668ce08a0f332c6704505999a338a281cca31969002e0058c928a03002c648446397d609ea0fac46303ea2f0a231cbbf17b109ce7558272856f3aa413942a99d563aba14ccea91d5d033e0678c7a84c3033c63c400b819e002c63e421784c2318a067c46305320adc15480cf042e30aa231c26118cd109e1308c6484e73ab413941d59d3e07521d3ce8f074d102e746846283a339bc0e843f39cda074215ece6905790aee70982ba8567384415941cb9c1e072c1f98e1a8397072c71342af9a860aba153cd41054d0a9669f82a4848334ec12040079a12001a13fcd0704fd09a6682826884cb3404132440599a6100e65e83eb994e0f8664c83df99060aae637829d83e2317213dcc01047107c61ed81f105560a746118bff04f507c60f88c4e87b72fa4163cbbf17a908a65a9822885832d441144273858209cc1f08eb884e709cc76042c1858e0b041f08eb6858309cc75f41d183a239fc1f58e7683a3074474342bd857a39f41f58e74857b074474242bb85760fcc70f42bb839638aa159c2b307e63872159c1cb1c510abe15782b307be3542159c4051abd0abe2018d6c854f0a9c15783df1a9d0abe2028d5c854f100c6b542a5854a0a9c1ef8d4c854f10146ad42a5880635a2120c241054a0f7c6a542a5880a3562120c4031acd001e1208007084e345a003c0071a4909fe160827f084e345213fc0071a4509a615e8269084e344a134c0071a41099615d8265084e3442132c0071a3d098613082b3019e309c153426183e2314a11cc239055e0a9413f8c24847307c4628422984d20f6c11c82650452098420543cb86ba060c0d885a907950b4e51a850905a513fe515819b05f513e651789e3089101f60dc808100f913de51587e90831105e5198509082d13d62578986879f00041e740a18372031c050807c89e706dc1e5444f946626ac187844e89df06e4052807c834706e40d140098012286a1a7c1b9069d0de651a837905a90ba651582a105d10b7e16f8a3489d70f0455083c2848b18dc3ab824480ef01cc03383be80d301a403b83be8523241456d890c838b28ac1468a850521070e51381c314f60712273c7f3001226b44a08a1a89c328d42738a9509c113963d88a2a818b06f406244e389ca28d226ec4dd146911162228a3289bf1e1c51444d58f0628a2269c7851451133e3888a26899b00043fe44cb92c228c2085c10b1449132632c8a2489871ecc51544bf8f5e28aa25ec8bf145d05be0b6816e85e3000417844bb918228ba25cc859145905460dd8150896f06e403e4105820a2892087c10f1449041e0838a2482130424512410d821a289201bc1b7006d111e2238a32896b113c519444d889a28ca225c44b146507260e48a268967070c51344ab83761a82128c2511451095612a8a28894f259451844a58e1a289a24ec70f144d126e4278a2c8927259c518448d90a228b20ebc1d7142512164e98a348907273451a44818f6a28aa23fc95d146111f64ea8a3488f7274451a4479939e28d223bc4df146911761488a2a85270a4c51542e785ce28aa22cc1b90ba90a0e3d88a2a84d71eb4515422188a6116451f4043808628b42cd8a26819f0a0c0678c05180e2ff45fd81d90442) (ReplayFast.packedGroup 6 0x1cf64f681d68e6f0eac40184cc8e6b365c5538d98890328ac36987e509011cb644b8a2e8e4f210411640279066009a118c097046206ca392ca3508ee2ab42714723926e19ba38fca2b04d62b5424046278e1a06c44208902826b04d43138bbd03b22f9c35080cb17a209ea09aca2517a618d45de81348e3306540cc81ae821b043451247178d6a26541c74235812e06ca038c22f00e208d238aca29197210ec6618cd88ba728945e9813485d30af417485d28d9b189c3664713922628b2388c90d15ae240a004c7f30011026e16b809a871b09741c6470f94621ac41c7470d913a22840d84687914217dc22c4221945606c419c863704d504ce098813304420b5a212ccdf084a32e466143899226224c344838903610a2e1498a6d051516ae44f893508d1162e4498686842b16ac36a858b04291c2e4498709922e2412383c6d509e50e7e5148513073d0c5618a8a2a8dff289c15184b28df3016c02e81048dcb0ba472044a39466128c22246e388be28ca36fc6390c6e06c22a3c08f0a8d0f060ad847e877f0f0454e83be86a70d4c51646dd8dba28c2111c7c502ae289a047c08f0445000e32c800303651b762658adf09251b6e00183d703651b660b384448ad325442b442559452095453182508d9f055c156822e8d9b24744824569905a15a2365c99302fd18fe51881b10a9e18fa24ec6d3093905f625c80ff02f91b26516880b132612e42e0817d82fa06d2304ca2b0a7e036430442d5946a086416a41f398fe32040f981fb036519f620e8605814e0eea1d1c67d0745173e3398acd0ced168e48e8906811708bc045823282bb04c40998a3e82ab05540ae81508b3702ac0d944b78fd2166a09ac1d904f604d45f343e38a9a107c1f1890c862b18c418a4451837e06d2213ca2f0b4612f21f5c4510b9d0aee25b82ba839712dc0e542c18582109a120c5d904810a962ec82a484530b0411483eb19e10a9e2ec82a68a2f176428b42618582098210bc2c1042d07c611482c103e1033e16080ce8a6b0b04114853487c30b0411483e088070b04114840285570b0411482aa853b0b04114829c84f70b04114827a83b30b0411481d887bf0b0411483df1989140e005850287e711441f941d188a2074215ec451057914963028524856712dc15946c78c0a38ca174c6051c6904be512812f0082043a0b4c16902a10b1651582c505d118ae31588a912051b160d7824f0d870c341dd41a58f821a9a0d0c1a1034a06ba20dc41b14551b06515829314ea0be230ac6150de2161235cc1ab035a06ba35bc31d19b91abe20f89350d5b0c3c1dd46a78fd21bb43db4311862228ca086c10d14a6042a25dc4bd15ee12ea267ca27099e2b7c1d44271999e09c466844f589ea28ca2cec59d0a261a8e3b28a28838b28ac15081c4869728d4286834a8d432ff43428bfa870328ac3b28a2b07021f9c57287ac8d3f1fa4399469d8a7e242234dce570cb2396234cca2b058a032c22e469784520b0414e846706a11a3e48b862312091a3604783908d1320cc343c913120919fe512810914b6043212fc08704be08da10dc7530eb228a410d82c305f119ee6c58d6f1aed07d63f3876303e919b606c82a10a7a0712230c4611465199e20f8937067514064c9898880170b04280866d18da19a4333800a8cdb0984005466983de3162302ce2d0aee38ba160cc1f02b63082114ca2d045218145128599058117662ec8a2c896f12dc516409981322892333c217019d198e31585f308b11986250848e8af318bc2d385788cbf119c62d465d94660c3c2f1c4a10889011e51785e311d2094a012c047004a00da112c2251465196e6c18d8a8cb325d44b981b4896312c425189828b9b28ac06585cc80ef01dc034810e8c9706c40fe86448c8f107c49a83c48b4b169451846458c5e169c10a413597fa04d45fd463f90020e3a08ec11d01c606c206dc0db01b2241231ec30f08260f1231dc62b0c5e06c2027c04f0c2700fc01b40f78cea03dc337417f946228b40da856b100e05fc25c461193fa14541e2460f8d021a0c52045a395960e2a1d2c1b50b460e922f6c67d0bda19d21a7c5f3069d183651581a7051f0b2c147460b934228c2178c30b05e104fe4c98a2c813324ac516407f813201fa09cc139027d182651582a303360c621a6c9e3145d08e60ba873282830d340d94139828204e433841f58be610820ecc1f503b208e2303c0430b2e041a302c2c1008608a2301cd771b15180672b89751cb107be63f81ef190111366f283d91bcd089e5198227153e11322ffce3d1c9917f663f8745190117ee6528cac8be30c3c28483c48bdf333c3cf8cd086c737941b18de682bf134c0af842082930e2c0a483908bd728c44a4880b132605ca2f4c32f065206ba062c209041606ba04dc09b0189179e51582a3031a0c622efcc7f0e8232022eccd3506a634da25bce090aa6382a1e4c78d096d0bd61e48a02827f04fc25d41f9945a202c0fc414385ea1794083413d97fa2fec09e81430365175e25581b0896f1e4c52041159bba37c203fc07f096d030606080bd01f204520c7c051031d17561ae89808ba739042e8ce4f1cbd173e1f982bd03aa102c14c8361056d173651582a3067d172e3c881b48b931b4436a81b085c728b417181b5100e07e20b9c38f02e6124a2c4c5890429171e51486bd0f1e))) (q (q (ReplayFast.packedGroup 6 0xa720ecc1dd03b10d4635b835087bf1adc0ee83de8a071adc281400b8d6e002c6518cb683ab21c40ea436190e20d8245fc6211b6d22f635b8ca091771adc64f48b98c4236e236ac6ed1326252441483688307060c36a45bd924a16f22e5c78f0b9522c631287b6915f0c7465c465988c206f432c48ad945e28c4405814d036207dc090856c829b05340a7838e915728d4137821105a122960ad84cb161a0f02451ccdb194a125a43bc87701b20a041448633114628d42848a2f10fe28b2451c0d90c6628bc3f18a2c9143204c2594877946221dc516883103c922764f18a2e913328d444985568947144c251479b8d561e6a444c9371076241a442c5ad13521cba29bc53704d11fee49b87fa8f0b28d44f287849103264c4a4898090ff20c443f45678fce1d342b3487f9226162c148872d09b921de218842f073921d64a4850090e7202c41246a38a12144c3518a348e6b1cd46c1487194663a6428a8e9a884b332421247678b061fa43db46b7992a081c64b420f945232ec66386b6840f083c5158767040e28a2437c553145920f63728e4e906f20dc41e81b090d3150412042158c4620f410a4859878629a41e2485786120cea42ac759145603640c682a30435214e156825e8ba707745f386a1053909ee0ee827b0ba520066578cc310012146489884f83ee0a42426c7711b1d212e4178835036121260d78847814a0eea415ca311326124a13dc6a104f5209651789130715032641980c88f4b0ac43d287a08f5b14f43d646d99466157c18786d890471bd4255482182b60e3a40fca2b053e28ac106826688a30f5c47384508c0b144c302467d861e144c33e481d84d23364677481b876a28b44c98a309033264c51842af83fe1b02134c2af04d10906157824084ff0abc13f4511855e1442003c2af000d205e4ec860e902b186448e890e88a311440d948138c1628b2408ca33061e105c04484448dff01040fd86fe8fd724741c287eb1209203e20f864700da08d201cc8330071018e0318065077501b61e2806d077520362848515090915f614f857c85df28d444982ee900f185c3e087b68eb725343ad480584260ddc051807c8bf73374212843b0bf51b8e1d989e5045d11863718461036516162d3858490030c7466c400388c2000a3ffc8b5116611fa3fec60b14591fee48988271219044e6cb8d9902260502076c7bb0f8e290202bc05701d91fe63ac84b680071b8c00147f79466178c25087af811212d204dc08701351b4651788df0f5d178e2f18a328baf02cc05b86d10d521afc2eb44a3946605ac25147f59062244c14847f3932a13d212aca2904ba058c12a44f5894213d23f8c98f134a262a1cbcd97072e36623f7c4ad00a60cea3f5c62304751f8e418858a85e728cc25682f28fc328d44a487a8855f33f41588cfa819f0abc06787db18e9033e0678c8c8fb731fc6408a8b18d918866d78dad112e28ba2c2c6210b09175e2a785d6812f0c0c1e2809706851f66345869103691f5e1d984c109091f56100843102d11c7e376871e8fa7012c02281c88aa328b42a884b88c530ffc2038401147d0bce519850b05e516264198588809f067c02744a79462132c57c84a683db18a431681b083d307b40f48a3e88b3176c22c47cf93122b9c4bf41ef98b610a45138c89191607bc63684048f9b28ac06c82a3070728ac1c183188e1307dc38447c98e5a1c2451747b594560a7c062828c8afb07fc2be47b38fce185c33a47b1912628ba3d7c809084d13ce05a84f28f5b28ac15080d905191eae2178431095d1ea6449879e8c1b28ac072860c89e70d74279426d999e09b466847a79082210c19347a194560a3453882928f3f278c2ec45d58fce09aa21cca330a1210e4112450f932a1752282c50f0a0a333c6688cc719762a5c65c479b946227941c747999226224c4874797908626023cac20d052d1e4e0d485908f23004400b824f0612104c1dd45d9946a11e457a847c854b2f9c0ee81d884d309a4152426184c23232157c0cf191d0a9e15385d9055e36023bac2a71af91dc61538d7a895f039c3b842b5895e28ca158c2b1144e0ad43ed8a248e6f0eac3ba42f1802a0bc236ac0b90e6d069630b81a48aeb15dc2ba45798826107c3c64009934e0022064c6d50af1013e064804e8d0328cc18784af088916e637685b88ac3185c3f086810ce515563ab85dd0aa9062e0c585608c2b20d430a47078b4e1c1a2b4c8a70ad10a2e1458a2a897712ec51741f583ea28a2261c4c3145510a616084288f1b245c30c89088f17210c42081b08f13202c4c9848c8f0f10bc21881ae8f0b1d6423c4783946a0e6c23b478193c628d23bfc1bb0e9516563f287650b291df62168a328ef7202c51642b39c020aca3bcc5ad0e5500de0288036859b03941664775836207f435f874f0eb50b360658635059a2892178c55f05e11dce4a489e308f91dc607481ae8eb71aac25546158b4e185238bc71714610b3648b82cc8e97037407081ae8b77202c2dd452587560ed215dc2bb0a491d2651587e510861bb438946c7906228b2119c29d05560d440f78c6c80cf019c0358232839737b43638dfd03951c4e3a1826a80eb1c4c219407380e601e4119406f80de01d411947478fce1eda3a1c7630ec206c204dc021003e00641c6809a8e831cb44828917145d1cfe41d89371205) (ReplayFast.packedGroup 6 0x221c520434786760d1c4138879097125a6043810e92cf1e2c487485d8622217419d49659466142432e434b869628a24b1ca2d160a22540fb80270819003e49b841f0952003a4b0ca2d0c622584254841f126e003a4b0c83101dd003e519800f04950e66102850d05ed014615887c5020d003e5198051009a24dc284830f001e20441cc82d10c95257e318890a92b310a423388e684ef1f9c13b49439466142400743ff88260ffa49dccd904fd11de05f86b308ed04ae09580e307551dee29d8893146912363bd848c90bb28b4413885d09711cde39b88e484e317bc13883da925728b44058925145a264c4c2848d0b1a0eaa46dc113037a0e5a461c40504f618545e94847945614f414f88468e471f9437688b08bb316b439142738a9e17620eac1d504e522f6418898291631f0445848bb8c62256245cc50d05a213a22e3ca290fca1d342e344c98a6e1324114413b8b5a04ea455c14902fa0e2a157ca2b05860aba3e6ca2b03361f32452c7751b1d070e02081c2904724ec1cb45c794521af43c785c6879f0e6c1e745d79456066c2eb480f95a20d920cbc19702a11dde0bd81b48d2f065c34b46ab8d560e3a392ca2b0336207c538895a8b970ecc4f1872488ef1d342e58776856f0ecc4f1847685330a6415b47518a1a1d42403c5db0721201628488ab05a5171e1b28ad10b8d05d60ba847e90032ad423b47ad83b210123b4cda50d210dee515837b06fa12bc2e6442386de108a16dc2db05b91aee4348264828b2ff40a28bfa8d4b25343b086a50d76208a2d9c74d100d108e28484dc871b35bc2114251945216cc1c68251036516ce0558303077904260878109011e16ca36ccca5195a118c495442384ca0efc45f84231b06150a30ec9350c62242222cc61d08b10f6e1ed8c7e85cf1c6417340138b421cba007c013001e1b6234ac0b111b5175e515820d0f59144605d87690bad0a9e28882a6800f001c15345178a22145a154c0070a2d07560ea82a88533075414c46939172372a348c8b91b91098613088bc819f033c45e427f99ea09fa345cc8b1175164628a8a328ad71a5434586910d2616442b5464b926a203a2eac5d5145500f648e803c84031e2c3254169840205a235bc6b7145d106620c8a2a85070a0c51547f9918628ba251c4a314651bfe37f8a268b0b1bac2c247a98c621fe2279c0b109e51d2642087488e9f1ea451a45dd912a17722f6c74f0bd916f62de8a2e8f4b081c3d24715914a28c2063c0c71009096e188825a84d309a438a40a1810202823eccbfd17f61f6409e457d831a15f2134c943100108be0ad822e845308a4134495d9226188e49a8908855f28ac14f82ae8c3f187c31181b092b728ac14f820d0525256649a88c0929f0d442314947922620c44864387906224d41c34945923e23920f7c1ef117522fe6d188be923f264c37a86f71096247a0c1c6f7030608b23c6c6ed0f19250e2648cd8846b08d41e2494187660e4249ec83112921402051c41d01451cde42188410e6d236e05b88da84f309e413545d58e9a07b42ea45558be6155249dc1bf0225132621d8cba8483132412047d9800a1f62499c1c902b60e3a498c0a906c9173638c828c8a8320ec47244198fce106214dc29b052d132646b854081f703ec26442a5854a09ec2e68bd0925b176c1d5492b8e2a0c7466c4929856a25243768464923f0eac4c4491b906a1d0a485c91310622412205ca350a12102a423ca2b041a10dc21a8846920333cc13f44619cae118472c445187b21142361c509035e0b44361423580da017c11a48e7991222ea472c983161a25fa424c24f109115c62b884608f3f28d44a4879e91c713b427448e18db6072a051c377014505a60ab816887b70f6c6404847895e0a323a8c377108d17762ee875085e30b4417881ae877f368445f40798c6a1f8a035c06b00f20efa46fc91305212376021848c91b7187c38447518ea2198a162ca2b01960b12051c0a3077523661a88cae91af0d4424b425181120942228c8e908a1231e6d088bf1b8d1ade4f186b69057202c41545e18bc223a44634715995e1c52451c207040a0834514871f94561f9438f471599721c5466188a2919f278c4eb48cb99de09a2464c351195e330a2cdc3c500da166a462c3090775206e41d881a8ba3289c0f5805b038501562d78054815f13f405783c48807100c12043eb8a561b942e883ea851f28ac072828e9187202c4f181488b3f395c32c8e58830306041c543cf879e06ba23ac0cb054211d22c4c59f0b1123064898831121d0a0e3f4841b15de0a0a438ca310fab202c4c989f1071d1cfe06c86350e7d1f26418898a890328ac3b28480879706dc1e544ab8d7e12aa129c80b04a511663b184588f1b1f943db475b86de1f22170c1bb0f1503ee07d82e08bef081c3b2828d053e28aa2f6c6e90d7e1d6a10ec21d09b911662fb8458824304840d845bd8bca16f204bc5af012d0e962f683a48db737946f3844d0db60d8a1a7c5db069d1ade40583908d2f055c3ea415182ae0542205c36f04dd00f649b803c879f0b441e7436188160d8225fc88b126a1e32119c2b1053e12fa0eec6b703ba08ca310c6b703ba1a5a1f5c87107d508a60ee86b704510dae310836a83e307740f8453583ba1adc29a43e183ba1adc1f0440383ba1adc20142ab83ba1adc155429d83ba)) (q (ReplayFast.packedGroup 6 0x7d430e80b90ec6138c4fb89ff06aa1714343832f145e0ecc0bc808f0f3a22dc4c683c085b728cc16d887714490b6e16d875714590d563a1878c85b728b40748a330b560a24142828106aa0e1c0b482db14691d5e41887568b5718cc3e987d7144a03642d58a2c9243212c04147d78fae28b20ebc9910f9624844ee81d6937f26944c68986937b360c089851c932f20ec2b947d7870e1f4e5198a35086e10d4257839d144a12fc5174537920e2c2448245358a6a0c7429b40938b221f5a019c093006606ba3abc91d0c661d5c58489068eaf20c43664623913e188a271c59113fa138a17ec63311161d5a02fc58d0f11016e3e982fd00be016a3abca25122e24d44d0890e88b71d5c3c544559076265a0aec99f08fd04ce099845508b605724dcc7e90c621762365c6cb1461220641888808b93172425549b78a261b124dac53b145618c426149b38c76009c48349af9466128421684168e271f943894725945614ec39243678a120d9a4d1c7ef146525d62c7897492fb17e449a87e70c6219d2336c20d0cd91d1e3b287468c572604315823a902b24dc413881492c3222c4a347858a9e1e124acca35112625823f7c41d061e1fba213ca2d122612321b4c4bd084e023c083432590760da20d0ca2b03420c9217cca2b0542031417c48cf945619dc54382c4911f27f44474801946a20041d8488f911a2524467487386ae28a23cac29f0f2921762898848879324dc1e4480f946a10b429c840a8a8b28cc18785448c430cb44be425f83fe0a8412f41dd8c420774513460b861e26ba2f7c7650f1916a618e85ef14510d6e30c893506b5159e2168a328a2b06c42d385a884c3098463f80cf042e316c62c8a89190112565198515140111de516860b092903ae512861b01d50f863f3856684530f8411442ab81662172134c2ab04d100de00880368187030c23b4805900a28d21bdcaaf06f506963ac81a48f670cb43d945c582c217121ccc3991469108e2118a348e471d3439145b38fce16ca3b5c873145d1c3e51a8485161611e2068c9d5146901fe1bb821f01a201fa26fc8a90ed50cbe514880f09bd080e4d1870e831f0cbc0c740a184060282027c331009d1166447845883df25640f7401d803a00640f949b18046007c0f949af8a260ef24d6c043020d26ae2c283131029020e4a48970806b024c01a808280b30d1402c833a934320c4516499d92921e1242ec32709550e361c68a2c8d331a6451a481793ba205a0a7c85d146904860a7812080b7016c0e4499b929228c23e6ca33096a2a0c225462d945614fc3e64355944e26642cb8354875f169c31683ae9177222c45d49978c6224dc07743a1840e1d943ac83a11451263e4c98a2c88d3107c2098468930b278c36c497d8826092a4bdc01700220b4428683ba92e3264c1da46ef83361bbc51547af8f5e11123b5c76b0cc5258e250830b0675249e519830f0fed05f65178a2d122628c44f1899f10e61fe40be484f909e28b248ac05f0685213e4188539109e28bc4898290909f14ec45388a91396213a0e1c1c3036521ee5208971082d1b7623686dc909f28ac2c184f68f9f02242cd43c9904e1e621abc89306ae28d21afca2d101628b44c9835e847f0f2443d823e8d731e2c427433794560a8c19b45fb8aee1f3c57586b9146100de0d08036841f32b41078cc90bf5168e41885a285cf28ac15182e68c47186431146058b5e16b412543c78a260f1a127c24f0c0922be209887d861e01b2415c82b14611ece42283df910228b2134c27b058231d44738caf07be09a4114473d8a260dc434b86c48db328d444984788d7326544c0460f8c1e1eca2b7ca2703d6010449944c9924e22aa1f0c3e109910d0e19e8aa50685102651788950add026620480988acf1d342b38193144d07ce0f98467144d1a663b28482870f247444f83868cef28ac15081ff0d310d4648a873c845309ec1608c7511ce10141a886d9194a0f8411488af0a6d15ee103820d098511d635c847487930f2443e823e8ae315c4516832d108a18c42c58a350af610b4519457b8ae20cc4516832d108a18c42c58a3500ea2254448857b095219dc235853b145228c420c880b133e1d844b14975945a267c246496b883a092a4b0ca3513c62582441c0271029103e514816b081d21e644188788753165c1d449618a9e11e21abc89711260e620a0c3570281257e48980270521248e318856690bb0ce423c474f86d6147a1e0c3c1046d1b7602781ae8b8b05dc40785c48ae315c436e8a351126257c51646dd8ae225842168a328ae328c4516899f1226202c20684a90826248c2bb8571124610b45194571946a1d3c4f188930dba11e423e8207067216442b88569009a2172491ca31124628d4449846b0f3e28a2491c36f082628c4516899f1226202c2548a33082e204418785091246166c02683469247222c45d470f8f8e248a33bca351466250c402417d945a202c4f1848d02fa163c2a7870e8b7f16fc51645bb945a24942dd8a2c860b0c140d94571945228cc187816b0ae2111a338c67715b219c2139ca3513c609ca18dca31133e1aa44a9831a871f28c44ca8949071d248e491896a92df18c449a80270f3125ae4ef81d6881b28b4419840c8ee71dcc51a4837926e20dc0774887804e05f2108c21103152046519850910210d1e1a38a2c90f3) (ReplayFast.packedGroup 6 0x161208cc6f11086191204ec09d121d032e4838385013b260433584f30475025e0cd838281270c24254832b067502462c08a2a810b31b4233856080c7083c4804061853e173202dc3b1156e0bda02ac2bf0535012e24c849f147d00b60168a32808b011402584b280671bdc384402d813a00cc1448281005a015c51884a1125228b2019c9370066016c03182890502032c016805710ee0c3c518809d083e1bb402a8289050200b402b83fb02bd015602a884506560f7a02ac949002e004400a8a250c66016419d8055023228bc2d5889300c21c2a02ac011002a015202dc063005a21dc5128a31050a0a0404e82890c6600cc02b8949061e107c3d7844508d6077c5148667067a1654048805b0ba2192a031ca310d46142444c8a2e80af005c0088a35086a0b4a016c877144a0a041448633006600b451a850909ba1d6c4188a2c805b28c40168877144a015c42286330e1628ba02dc845102611cc1da40578dda1eca016c033019621dc512830f1462027420f8285050209d413e82890c6600b425789490dda1fa40d2815502d228a41498595065e1d1c5138223031605440b6840300b6015c2c88093088610841a280a9046213aa02bc6ed061e0214457811f012e06ca016ca31005a0ad4250893d145900b60198877144a28c404e8285051218cc376894903ae00b41b385130d4616744ec8a290f1a1ef402b88f90cc21ff44c589a7134a24bc5204057910228b2016c30f013a107c1448285006628c44a4805700b200cc065830f088a027420f806310ee00b20b4c1690a8a1fcc513415f81961bb45188949061e027420f828104fa23ec0fa859d0109047e0b684110e5503ae3bf831280af1bb44cb815f064900b6333802d023e077c02ac05500ae03aa2e3c59b096917163cd8a30821b107c1f187110219084621b82108a37177448b86b88a33146428d87351b1d15ce2b9820d040e16022d5c1af05a22312202c41d014e0c244bd431784f61012061c7c10bca27c4061413385ae04cc18383168b031bb427b4573841a28aa2b0cc7511cd15062bb8981085a28ca279c84309e50da6517838b12320da227ac4391301139e44b836f0521138e04783948527081c3b28292897712ec5164485946612b44a14465935220ec4c14441935215021d4ccc719b90d364d787f7066701642cd42e593320ea2155c83112e100ce2bb8a3300660ad455986ed08ca28b2030ca351082210c0a7834c8067027449b80cb1466027420f8a31061e00cc04e892f127228cc065830f0aee21dc512841f14620a0413a8333125e24e42bb841f0c661644351850905ca28d44ec89dd0b3a23e445388a90b061d9c3de8a41137e121403086e302b60aac2738a2c8667018c24286ed137e0ccc27140339452144c0318485006628d4376888114590cce2bb8877144a28c4319876503ae17bc3de83331482276422082e489cf161418944e3946a00ce21b855f006600b419d448588621e1c236802d049511664f185ea888315dc04e841f0196142421684370dda0c3c031855f006600b433382b508ca28b2201c9a90ef10ee63ee87b6873f329418e8402866b211441d87ee85bb16bc422830f082612b4433833a813b28cc43b8a25013a18cc2e38a3310ee289404e863305ba10dc21a84af0b4628b216eca3310ee289416e80e50b890b7622c86ed146621dc512809d0aee28c4140827d0c661fa416e89a90ae616b419a83cd107220fc2b08673015226444c683390d060e7c2c8880d09ce205a1cfc485066628a420783b90ef10b763198a31146621dc22c84e30fd21bb4512830f08261ecc2c086a70bb6032c5198877144a1164319827d050228c404e857709c603a407385810d4e1f2c37687b308260c3c15a84f5088223944c6839f07ee0b741dd89fb13ea16aa2edc33b0b5e28b4339891d0c861adc3d845c7946a10dc21a84af0b4628b22e2c6330b4628b2242c4e7102e12122d5c0a90c1d16063b7876d124228b2271ca250b4628b222cca3310ee027431987ab144a168c51643c181de245c42181f712110b7647f884110860b721d1ca3113c620aa1aac9930f91027637680cb14620a24140827d0c6628cc43b8a25061e0d54209842312921ecc51785cb06ce07d4042c44f0d020ad44d48089068a016404e859b065e02121cfc4130fd228a41cf85810c0a1194516439f873e1b121b3c6a310190d562d18a2c869f0d9c51a432f86de0dcc3cf8a2e85fb22541a742dd8672120a16dc8330c8909de2ed8026819728cc06588771449032e51980cb145216ac144828104ee0fdc16e8387145909de25f8a2e83eb0a2414289a107f625fc4c5815f90261982065c5ab05120a043198277145e0bf40af80cb01c228940fa8a31145e223c0dd82d31465057e1408289146216ac0af82db144a21dc51942db945e222c19782da85fb057c2d58a3105120a0406c80e505fa289416d832f945e172c36842fd946628bc14485ab0502223421142db874625f213bca2f0ec21d8c3c5827701b20bf213bc88b0c6624d448141f5922e11643c5853682bf28cc5178281051216ac16d81f5144a28a42fc87e7097e09dc0af8765084509de0fa8a2505020a242d582db097e28a44fe842283eb0b6c51485ab05120a04319827501b2032c49a897d04ee28a451886a514521f9c49a8a310b4e171c35e870d0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x219443184b885a716645164279840e0b2413c423b8476239c34587db062d0b364a7881d04c20b2e18e8288858b24bc488890e858310bc18585e2857f28cc25087cc855f264c1a342a588da1fba0f4c55d07a60f540f4429b92ea28b2051c509061e028a14ac5090d590a4e4808014851f202c48984b8851332e446b428594521f9421042819126251a0ecc1d911ce1a2c3ed87ac800f140c00342098d9628b20f8c20903e109fe6d3869084fb369c349427b9b4a1a4a13ac7751b2109a63b8851884c7336c13f426199b6232a12cc2611961094e1308cb28017098400540cf819e32c2127c0cf001507760ee8462848f077424b423d83ba32ba11dc27b085108c613d82c083b30764214422b84d214d2114c713145507b60f6851483c709a4114419783c628aa0b3c197145d057e0af8a32823f059c08f4223930a28d210ec99d1469025e35a87d4800f141400340638546025a003c063000d08564cc88311301082e3768440841307641604201945232e421d83a883eb1bdc28d41ef8f16262a0f1c6e70835078627e88e2821721bc08541bb91260de20cbc9f104a5063e4058a2c831718c41e4415f8a120eb20aac21d146904d62d387e90b8504a63a687b90771049e0fb89170bc1049663f8c81003a1d142cf411b82e622aa02dc05b109e10b427441198a7611d2075c3bf117e1cd42a140dd81ba081451440dd841a0374103820d14561c9c20c40e194660c2c17940dd817202c405b8a2b0dda1b7c38940cb86fa1e0451740c582da02963be8964814328cc3c3865c813b28ac374876d0835024e319802d04d501f6052822b04b101863ce8263145100ee2168980802b14646b78770801b07bc62c8c5b0df61c143e28a2b0076021416081d904f62f9c5e88657013a07bc62d803b010a0b0413d8bd10cae19440ec8be70f8a28ac09a861902aa316438287010df61bf438187ed00c2137c050800d033603ac049400d9456082c00a800d05f60be4093812500fa08f41fa8909120a19ac422872f056a28cc1878666814328ac38287010df61bf438180a10e32000408c8327040208ec2e440a18142032c0278a330fda1e1c06287ed00020cac06e85af12d5037639986bf040103160d780c50376065c0b687330b4e19ac07040cb81d6024a050ca2b05620bec3d283190412049c094809308da1b744b18a3280c307bc62d803b010a0b0413d8bd103b22f9c3e28a2b026a316451a806103de316c3e28c590076021416081d917ce1fb413d8bd10cae28ac09a861902aa1bec37e853d018e02840f78c5b18b21f1401d8085058207645f387250fda1bec37e8127019619ac397873314660ad40b68509061e199c22288450bf5032e0f78c5b0f8a28ac29e86190b4628b2050c41d05ce0c2451780a10b5e19ac48383c1108a1afc06e833a81431cbc39982b502da28cc2848435088902765148677058a233c0ca8199014206640ca8a290c3228cc3d8809d03721c6418580cb106228b2065c41d031e243c49a824e813b1ec430c809d106228b2050ca3501960b4420280a10e3103ae08c823b0f4e0ed2070c3130d39024e08c809280c328d4515820d018e018402b8a3281bb0ad439840cb8a7a186449a85a3145900ee0f78c5b18b21bf464088e70f8a28ac35082b1007624d40658a35054a0b0406e81ef18b2316c3e2803b1456063415784bf145d037651485f901ba0cfc1668a2e81bb2f9c1ad81f10c922f42065c03b0316188c48e8a2c807705540f78c5b18b21bf464088e70f8a1c1437d87030d420ac40c5803b17ce076416081f117a2195c0eb409384762604255878a806f06bc236803f006d00ee515818d00a60b2c20e80930c3228ac08d884500760384198833f145a28d448e80ca8077211438386191456037401d832b146a28b4062891d02be03ac219411b8fde28ca049c7a10632256c1048a350e96024c30c811914660cd43158981019628b447787ea81bb10745158a33145a24740c78a35067e1424242811b01ba16aa0c7c6190195062e0aa81ef18b61f1462c818f03160fe44d1418f83de316462d87c5145606341578a2902aa104c30c86fd1902239c38286fb0e061a845f381d9058207c45e886510c9219b406c818f146a137c0f0853f07f228cc08c84ad047607d44c085af11fa173a0f0c5e70f6a07840f1832910ad07d62098246831728ac0c6828e82ab07bc62d87c518b21c1437d86fd04ea07bc62d8215126e18640fa8a350d42062c5e88c590dfa3204473827b058207c45f382230e0a1bec232815504fa193c26f823107b909f630c821504ae08c41894275810a0b040ec827b17ce2f4413a87ed110909d651488cf135220ec4c142318a2228c2111cc5b0f8a28ac1658c59031a28a41bf81ff0236103c519418b98b61f1462c85ad0e0a1bec32886570c92190449b818b0b9e28a4232862d064228b20c5ca2b031a0b1451482cb09be222430483cd12aa062a0fac1ef18b6316437e8c8111ce1f1438286fb0d4207d40f78c5b0f8a316437d86fd0562195c32085ad13522224515820d01b214f4336845d05921cba0facbd104f60b040f88be70e4a11920f7c1ef04f62f4432a865714620d7c51741df8f1228b20ebca3106be28ba0d2c66d1455062e11d8957079505a635b8a2c82ab1f140aa808482bf063414a4155945614fc30641519066) (ReplayFast.packedGroup 6 0x21c4516423f9116257211ec0c3041a28aa10fc21f047508d673382bc812f15dc04b8a3083e314f449a8960812722946bb827d1b160aec1df852b012607c210fc6690ac107d60bf81d483b306140fa40bd9bb202f446340f183b219a407842098a3e045415d82a483eb07d414c41f1830a0acc0f8829883eb0af40bf41f185d205fa0f5c6e50a59079e6ef8df283bb377429141d19bba37ca005c00b0a0d073e12785048327002c28241859d160fca0c1ce8b03a105fe745836081e703cc51940a3814628aa094c2c11465049e0ee8109847608f207cc2e5144d03c60f888e681c305cc0bf40c3801e28b445d8a2e816b28cc21a80e0806f026414d402d8c621f9c261400f805a003c519842d146a1d642bb82ef145d003e01b87a9001d00de07c80a3005a28d45198509006e248c007403794520b0c16a816b094608641db824c801f02d400780a31466289c07c88770af9003e01b800f14621b54516400f806e1b1c5168631001e162c517400f805a28c451487e7006e1d64519863106420cb42098a2f12920cbc0078222816b11ac5148723144900de51a8a33144e03e405180b5006e08640784037945a28d401b80c301f228cc51a802d0ae60d3a061c0c3145d00de0518a33016a21dc51a8a27005a1214084837706ea00da084ca290fce28cc51a802d090a091405180f90d8e18c41a7821f08da28bc030800e816b289407c8a35146628c42848a2d016a09ba07cca2d005a028c29f853b146a1d64518863101f103ee1478a2e81e706cc18385c681870dbc44b87fa817f28b45188409145e202c4f8891313260eac13f811a801f0c3c216850904960eec2d780a9001e19ba05ac72d0b7900b60168923145211ac31884b70bf61d5422d402d805a11ac5188577055628b2051c6ed0505024e6e8827a80c3107c20980ee805b28bc5188183146a28cc01680f31452177431885090fce1d3451688311226264c405890b01de139c25c889112721abc11f822d01520d940b684f4805b04a45188183146a28a451980fb0186024c4f880f30bba289c31887e70e9a0ae4284830f08260dbc1dd80a900c200b451688311226264c405894511ba12e41738185014619bc33c893911f608fc08484d306ca15ac0b6843880c328cc0c18a3506de14242098a290bba289c31887e70e9a03ec15c819314620c3c2568419016a1d2437a83ab017e07ac0f382350b3601841a281cf088d030e51889f10bba14243f3874d068622c40fa891701861e2c37b822d06de18f42e083ab1006049c10440fb945228bc3f3874d144a22c437b87c10c6228c42ee89f1122e17940618727075616d407d8208825328bc5168183146a09e42948533005a28a41a881f5146227c407985dd144e18c43f3874d14660c2c15c81930a120c3c25688311226264c405890b01de139c46e889104fe24e4497864700ee08b40f481290f2e07242bb8715082e25b443d427994520d443a68419016a1bd40fb827886a328a43a68183146a14f404840bf8bba27c43a481b10756200c05f8043131e109a185c723144907d63f385b3068607d213dc54904f6377213ecdd10a4637746de827484f709ec185827c816b02cc05a86f70ba90c964c980f486231bb44d488e480c328b44c98829145e1bdc37a81f7081203d4030885b123d0b7607a885f01dd0a3e1b783730aad060e5188949145a20c44b840bf914224ca030c6f50305008e6688061199d00860118021022502f605e80bf0649006600c801b022509e637a855512be28b207cca35145e1024449868912b103d61478a2c8127024c51389950f7e1ad41b440b781f203d424d40a39466028c1884093816e024c1028a28812702dc31883e10fce081c390841904f2024c3ca42a585663a2c1f542459466028c24282a481e71f0c4c8835081e321dc2ad40b7945a28cc16e80f31452142c1228993145e03c441883ad016e2142122c397145d03ce1d48a2f075a17cc12240f1906203cc0788689130215dc19a43ad90621ca44a243a9945e0e5e16e863105e6242a1c2c63108d10b761c282dd010616bc36a8620870b264c211857705ba0dbc1a7872913110e0e0fb88c086ff253c01740eb81d6371a018ccbb006228a21b4ca270e3612721a1c7550dea22c218fc99307562602028c8a500a109d66bb827480632364018431991b2253a188ca330fde12142f4427584ea0c6213fca3113e222540fb83ab0d55090639d842a835328a465d831d0481067601c876110a1014633d827e8063330c017c31d103900a60ce8029035a0c52014c1ad1456067c5138031005e00a40db837f146228d419c88a712a228bc4f180d10562200c1b481890f461eec3e38a2d09c6267c41687990ad201442a883e303520c4418f887906850dfe0d6819d09ed04b6512812d12d10a0e515863105050df63c28a3486f32894087810b008612321adc6f513010d1e422841f07da240a1a2c33d06860ad4376897e84030804652820e82bb0574518433f877a2ab41e1433b811e194c0854133826628ca132cd7904c90cd644b889309b90cc65198447156a112a02dc4fb09da016a194c565146906760ce86ef144d0c9e284887c864b0e5c5164321865a1fba042c23b010a316a18cc76904fe0c2e39a8d8a852f066c14f829685f728bc44d880685f3107c209890c85e7224c396834e85cf)) (q (ReplayFast.packedGroup 6 0x28bc51a889305fa09ca05cc019146a03a44538085017228b451280bb110624e40d389510ad2039c48e8a2f0126278c0bd80d104b6062417a849481d328945168019010a054451a833901fe28945168019146a247407440ff92b228ba074c0ff145d039e1c38a34810b02145188019146a28940ed8a26812f2c3c23d4093945e278c21f4085944a00640428a2d146a024c5174085824228ac14f819b010a039c07486c1003228945168a3514620e1c04b8a290fc228ba090ca2d1462006451a8831010503fe4f1880b05f503861878058812f28cc18784130d2e144c42489b7048604a2042ca2b0a7e063202fc0ff01c100f64a6835a804328b448e8a31145e02fc2c6835e803328945168a2f003220c4518880b13260f4405f4019944a28b45178a311016264c00c8021145614f429d883107a21a542924021944a28b451789251462202c4c9801903d200840e6883106be0f443128891112a07dc2dd82d3007a08b41ad8ab70a76122c238805f14520d5c1d98821115a08cc0e0405f845a08a2010c0190a7a14e45578a2d1462289430b86ed0c2a106c0108a29055628b45178925101615dc4a4894b007a04841cc813712810086010894b045100ce37b88351301008651586ed12e21c7c1ac891a80332894518801914660084516836f101e15d41554021945e25245168925132620c4010402382ca05d200cca2d1462289400c8a330c4a264c418875b0aea008c1a7835b130200cc51740238c4a1f8c5174019945607a40118019145a28c414f819506f6066c2ba883112e1008e011801903d228cc423840a807b28b4492894b129a06c4425805e804728c44a48a2d1326289448e8831004328b4517880b1126278c08d4019944a07a451681f3146636f45e88231194a073c6b78ce70552033c5188831145e16ec62d823b041e2404134836b1326202c0f88e671bf2142471c819917ce174c3508619047e02140938275043615dc00c860102e60ecc400803d1c92008a00cca25146207a4516891d03e628cc5158ce717a208c465280cf106228bc2dd8c5b0476083c4808d6f1b7a06645f386a10ba6021413a8d770c3208fc6e88e3900ae073c154826906d617040f88e671bf20d8c08a82b300321c6437981b9125639244d48209107a360c2cf816b1b16074a00ccdf919ce2f441188ca5019e28945188a2d106207a448e81f3145e16ec62d823b041e24046b78dbd03322f9c35085d3010a09d430c823f1ba217041b18115056635dc71c81cf055209a41b581f11cce256c1648e49041220f472b8e590d36167c0b58973037a00646ec8dc700420efc04b865a843728b44c98a2f10160f44418891d0b960cd408d892d0ad9066651981f3145628b451881e903e220c414f87a1033206540f2880483e707c45168831010628c20f8ca2d106228940f4881f0c3607c45198741069d07c651281e9103e186c51687e3145d021662d8109194a02120f4ca31145a289c5128597145e24941af41db945a28bc18d8a2d145e0e5413b85ba804328a418e8cbb194a0a7412386bb00410766376831483531d9420c40938c321f8a010cca5077e0e3401081f30351008e6e88d6f145a360c1048de51bce113401188e91046207404941d39bb2006446341cf819e073a0e6c625121503e636b87d10e7203e204ec89f126a024404e876f12cd008e517802304da1b6a0e5c93b0596098a0d0c9490341069e49b88271355030e65281250d36235c2d48868810b0214061837f0cbe049a0d0c9950dae261a0c6ca2b053e099a061c02f010b32e46618a29103a09c4166407d8462021203cc1a100fa28d45188a2f113221540618a2b0546063410d80791459068603e8a350342224c51741a180fa28d451889e5144e1ad44a4899506521d7c3ae878b0dae0c8c38e8a2d094a163c31f400993f2002203ec07d106228b203eca2d034215dc51780c3145601f451382a3031a244c518887113e2264c40585bf02b620ac2b780e111ba19640de81c90aba28ac5198437086a0c1c1ce833703a6073419841a1834220c451641a194661424517846b095a105c1878a290bba28b45178a3113e2030c51581a10a7a14a4299807d144e0a8c0c681f11226202c4c984e70522237413f8891016618bc4d980610c8e01b402381e900061c540e441a1834220c451641a1945a030c51781a1112606943fa41a1834202fc0db848505a10686519850904dd05ae29081cb057638f42978e4d1cc2076205ac7ed0bb1025e49b8619074901f60b58485012e08f451980c314560b0c23580b509a20e7403e81a082d7121404b823d1466030c515816b086a13441ce81c482d728a404b816b034e252451841a7812e28bc0618a2b0bba14ec5198509044a05b43a989e905d61e2c122416b812e05ac4a48a3082d705ac5198509044a28bc04b8893047a030c515824b034e0a2c0ed86210fea28b2125ca2f145217745198509044a05b404b875305d61e2c4f4824594621c5c401850e82d7030c5158a2f012e224c11e873f038901f60b5850906ee01f42774097945e09142358097145909165178245145a20c448984e6848b030c5148a2f0bba08f45198509145609142bb84dd0a7a28c42bb8a330a1226544a6894b0f160d7431d84b1106e03bc20f8935061e204420b806d0b36013419e814101e909165188a2f0d6a) (ReplayFast.packedGroup 6 0x6451382ad14661ebc0ac8065098a13641a0855f006a023401581c880d328c425384e3045d019e031802d14660c3c4e189c50b22019c034806b145a01c45198591138628b4418830f0f5e10b440c83b480e306cc03784b508be0e8c517406f805a06cc519830f1376271426b861114620f5c3b5406b9466289c1878059145a006439f820d1462206c36a884f09fd01a620f8413145a0a04517406795ea0242032c213003202043d784c50115018e4e189bb145e00b44e28065135e28c44ca8a2d1226202c3fc806280cb1b5c4e182151459018e0018492805b28cc4fe830f138a00642c88031010e018c016801905620a842404063944e0ab4034837509b60ddc26380630d9e01bc0398067035e0cfc01f810f0c6a0192034c087061e01b4457806900ca18d4363810c80cb11a4516402d803200c40438a3313fa0c3c4e28af50b2200b400c80310b2218d4035837509b6019426384d700e20e041ce807b14621a040d080d5014101ae31a80190062021c51989fd061e26ec4e28af50b2201ac03688af083e0d1c484890301ba0e0411b807f01aa28bc0ad838f06a622dc178866305c100b601684db098e018c037807300ce042c19f8a2d10620be2016c069005a083403c80770216010c0eb407980c601b42bc8a2e80c7131c517807300ce15e419f40318146002e0058a2d006214f451a853f1062020c518405f9ade03a2018c00b00c60dbc018404785ae0cea018ca3300c628bc018888b0a12002c209830f078a28b447988ff146227c42ba8046806302fc0188a290e9a28cc51780db0dda018c05e800b146227c42f68a2d00be16dc4c98413061e14240d383bb0f1e1af44984031817e28bc37680630016086401888ff0376150409f8a30806328cc5178063043200c40058a3100f228b42db81b081b71fa405fc063041a002c5168a31106202f406c84ff146625c403cc5771292108a02fca311326202c4f882a30016036403c888b122620c42b688dd0286132421380bf0d661af406f823908fd011e5178a311326202c023805e80c7018c5148a2f0fc228c2031ca35145e224c031821d1461018e00580bd01b2018c51a8a2d017628c205eca2702d502be2d6813b11ee04e2044ca33044e0afc0b183048043023c326816480271cec009401f856a28cc18785090ea2157c340854504921b0a007cdf90a3a01440b88115057603aa005ca2d145e002c5188409101602ec0078833004e153c4bb85c4801f002c5168199145d002e0058a2d145e244c51a800f106228c40e0816b017e008420489f110162514105899303ca03d4396888b144e18e451982b50546018443b8811082e14241878327078a05042d2859b008e0cf4364804902ce023c1bc400f945a20c45178a2d001628d451884090a76070439688911116160c05f8993036e18e451980a5135e150407a80ef00c21284284830f01122184199832b02a9002e517800b146a224c0e0400b801628b4517891314621024405800f112602ec0d4853b144e018c31a80db071225dc0de400f945e28b4518880b13e238e400581cd0a1a08646e88ce7122635bc6fc807918da003c0058219145e14ec51982f30381003e1558831038205ac05f802113260d7c2e08a331c9215dc396812b18b61bc45e981bb025211944c1807d02f6064c18b85330a52107c6c182b50d02113c15483270cfa0c3c40880af0b4a26f45f383bb0c8e166c0a281090492011c00e800f12021a6c00f400b945e002c51a88930381002e517800b11260702005ca2d039e20c46b78ce700f231b4514843b1972002c15481cd1ba228bc4898df903821cb4448889503fa28c471c816b017e00844f8880b03ca264c1af85c111ca048462d8bd31466392407182b51b0601f40bd83170a120c3c0308811096a080403683c50b36169448089bd008e007434d88c9103a007e6de8275017a05c400f40bd9b7a09d43018dbd145e04540e880bd06c5073e51781cf112607020e7ca330a1210b429d81c10e5a09ba0e6ca2f111607020d4c1a9146107065188a2d145e244c418890b017e038c1af416b945a20c4517891314620a6c05f410982d604244d885df0fb1051609e8453028904ee49b813a836328b44c9883113e206c20dec9530b8906c651689131016017a0d4ca2d081205f20d3ca2d145e10243b589131016221a0beca2d145e224c18d802702f9066644988de832b18ec41b419382f6064a0c1c259032505ee0c28252805f0c64017828904c103ae29582b3107a05cc0ba817f03a903a613280ea806327c4518400f853a32ec51480e9006208ac673800f18d9007e15d82b302f5006e6ec818303ce006c00f82b308c205ee41e81eb02f605d40fa41839bb2079c159883d0a5e05cc0ea817f02ea060c30088e10bfd06360d48a2a830b08c410f807c8307398411a417b9cbe060a0bace5f046905ce733818482e30dac0ee4109821210920b5c8d9084905964d68a24813b0274515413783b228aa016c02d145503e607c8a26801324fc00441298a7a03ba093c6950d1e1492090c9a903fa1cda07fca3513b227cc23e40f1931a26940f740e981e201f2073c30f08262172068c81101e500665128a310032081c51788a3113102ee4a482aa81730b1c0b84097946a025c2414085946a252424140199462006451a8a2d144a02140a880b90eca))) (q (q (ReplayFast.packedGroup 6 0x28c400c8013146a011c3ac82ad000a0e840478159040e1d94514825d06820ecc25d81bf145e1dbc00b87e90c62063c0b488f511e20ebc07b86750672153c0a58777099900165178019002628d402382ad0eca28a43b7876d002e26e43188071082601ec0028a2d14620c0c4898027072a024c3fc82c507ae21641f283f700421dcc0f681890ad223ac47683a704b501ee0098a35008e1d945148a2f00e228b4489807b0826027c518809307b2182c519407b83660cb400b89b9082628cc03cc4a101c101c60098a35008e1dbc3b6896f1459011e0098a35008e224c5174047802628c42ab8a2e802f004c51a8071002e28a43b2802b08f6224c5174017802601c4008c01906e2004451986970db9004600c82ad146a0cb403c8a2f1126004403d808f002e063c51840178a960e42008c36d002e00441b880a7082a033451a847908f628cc2bb8591005626dc1868563078e09544698353012a12f4023838a80f7000400c82ad019a1db43b783a106721b7c2c1807b025e0544516407b9126006420a807b11260db45168a3105fe244c013858901261e6422888cd10b101ee0d98a3101360f6403140798032029c20a832d145e081c1b6801700220dc451a88930db211ec2bb8a33136e158c4698353104a28b2038c013146a2274518401380e203140098079101e28ca03cc76500560a12009c36f0a7208145178a2d00260b7c5194071945a28a45178013145208141b7853905be28ca009c50d14620dbc29c8587031e244c4498013029201c203bc32d0a720064516836f0afe15345148a2f040a28c41b8804f0736051c0dd84f90ff201c2039c019145a15344458a310ff2278c2248071946228b441880370d9101be0888685020d01ae1568191038e070a031c76b145901560018631145500ee2bb803a809731b4461402d803228c40258a35005a02ec516404b805a28bc0018a2d106228c44b8894d00d60ad40258d830bbe26c451688db1ade1f6c0058ca503060964517802d000628c4418899300aa2f4c0c2820f0a2e14747248a3312e225344a5891303be079404181251bf217f41b1801d1b7a018c6e885090e9e38e415d852b02e607540bf8175107a0acc08a8769109a240467386df120a018444b832701e501ae47286f110a1018e16c888b0a6e04741c94055876a28cc4a6894b0aee26c400e81270d2a187c44b888b03fa03bc472841f061e14242cd844e809728bc0168a31000628b448989a91076140422081f9129a1bc40fb8861009500b6517802d041a28d44498055146100b603180030a7601ac2338a27033628bc14f802d121628b2031ca31145e018c3b9806b945e1dec449872d069e28ca031ca2f00c628d4106853b00d6225c1a78a3280d728bc5168063146a000c48988310521018e517806313c628c2031ca2f145a244c0158a29145e224c00585df145a119c51385fd00d60f6c0da825f1462056c4a4806280d71fe45184063946220240c084ca80ab083451a820703fe015404b405b926e18ec0774055805628a2025c913104e2432016c6350c620a32001ca2d06de000c29e8a310aea0aaa009c8930125000e5178a2d06de28cc51880130032036429e8003146600dc4074003800600b4449880f146500b6196880f05b213e41ff4003800628cc250842d065a1424209830f0699000e518802d002614f4001804b06de083402a82b714660d3c449805b145a244c171405b926e02ba02ac42d146500b601685ad0096015400c853d041a03642dc40559352054a016c53d00320364516836f041a28cc016834e802700645178a31031e004c0d2863106de012c06c80030a7a0cb41ff8a2d0132264c2df80b7020623f433940138026006406c853d041a16e2009c5a100960154513873b00261ccc519816d085a142434040558b42012c02a873302da029202ac0190bae015400185a100960404318867280ab23c45178a2d0b42012c51889930b82202c4bc80c10e5e03f424d404b8032036429e82c90fd20bb2001c003003100de22c8a30800728b4001836f146214f42ba883112e1000e1b7820d0a7a28bc001834f1465000e5168831112628c44f18a2d0ace202c02a899f06de083415080e50b7601bc2a98401080e00dc26480630892115c246868d029206fc35889c31392153c3ff806b06f2000c51981b9022e05840bb813105ae016c26a804b00e101be516880b133e01ba038c11906021f3202aca33144e0cb4216853d041a039414b82cf033601541b7841503c218a424c8491091d01be2a38607084d0176516883100b901ae021864d025901a651a802b0d31019e44987f480cb28d43b2802b1126025a015c06515ea00ac5178223146101964a48a3080c702640188a2e80bb28bc4898030809304cc00c4035816a17cc0ca4031946228b4405811a805b083442781c5031628ba015ca3300560ad42508a2d106221d4518402b938a019c422802b05f228b44898a2e80571644519830f003200c40318067005627140168a2d0032289c0208845055a019402e80350c6a0fec36681050df2012419e8827126e240a01ac01900820ab402e8034805b018c513802d13fa26ec4e1859100d201bc51640698366006401882ad14660c3c25a80f308be136c2638069145901962718a3080bb21142a683e7052100d6088810700ba012440a833c8057) (ReplayFast.packedGroup 6 0x1caa004c631146228b44cf86d31466000c00084a1061e00143f2857b145e202c489840d003a002400f889105e614ec114400980060004519842d000a28b45188a2f101626bc2b887e50af61b4c062800904820bcc2e5865912be1aa40ae401f9226000403a8257070a016200ec003112a242a00dca270aba01a200aca2d0952006451880c700a61074027846d0dba0f3c1848353055d001631880051459004e432886b01dd0036433886d01dd00160028a291466000c0008a2f040a0bcc4854005800600045178831121612240778897083e1154002400b9466142449340098fd203240018001033a26d2001c0031456000402e8a32800328c43768001001228b44c98831146622f401d82b51021002600c8001145e28b4489880b132600342068a27055a28cc41886f7007602c44a2842701be00cc1e881b70016010c01880091176139c01b80071466142415a8211001e0b7442f802907de14c41fe85270cfe156436180f3009202a42c98670801f28cc2848141061e018419e804d01a100360058a2d132628bc418803d00020e0c0fb841f121624d41b7802c801728b441889930c7218dc29240018c620002004ca31145a28bc4c98a33001200844898831007a0154155894b07561b7c34489070a6e1cb420f8326801328cc4c98a2f001600943c0803306ce01544178009061e104c07d870f00d9002e517836f1466104c45d8326800f001c5178631122622ec2738061001600b4518400b800e18c451788bb00c2244c2738dd118b6085c0058ca5019e1bb4006820f18da36f40c180191bf211540108d83005606dc30a804b0b4e0b6c2c48bd3008628c471c899310160aac0f288e5006e28cc72482b50026142419385f1082e057c40883b309e203cc055816d0226007409e869f0632008c0e58363054e00543a782bb001e19f400f8be71976078c1cf8d6f00a203a400d400f98b6085c65280cf041e31b40c1801d0632072c1538e39146237e45178cb9001e289c0fd8019055a0a1c37f81c9015a055c23b80b902dd003e672802f00a2003c00d80c300bd00b637682ab03ca0c44472803714660ad41fc8509061e105c4088332800f28bc51580031062244c1488891112a07f400380b30055001e5178a2b000620c44898291112222540fe888b0e5a31b462d8217005a1584673800b1b7a3294428805b0c76012c030802f000e28c2015c31f1461001e10b802d0ac2329406780071ba2360c107890100a205c400188311bf228bc0f288e51466392415a8327102238e408982bb0036231c6b78602802728bc4898509002500460088a2a80530fa41f2802a802728bc1488873145e139c0148012806328b44188325145d00865178637112a242a009ca2f09ce1064103802080231bb4009400d98da0034016856080030004516806714610006516803f0002289c41889991462009451780270062004403180470ee61e0440584c9058a061c0128a270dc20d544d388310fe20064032803f01da1e4c1a4806b0fbe03e426784e505420592035c0d9026d00fe516803f145d01a60358a26806f15d4012400b8016028a003c20f000e0a4a005c00b0031004601b8a34801f0044007401b8022006a033c0bb146901962718a3480c70e8c51a405d8022203a02bc011069d01560418a34808f080c51a403f8fc628d2018c799146900ae008826e805300442704027912628d2012c9491469008600882f6801b01f45e9800d0629005e5188a2d13260172008c011146202ec5164011802228ba009c7e504d500460088067145900460008a27000628ac37084f70ede05f2004c3391469001651989af014a01e4284830f0f9d00060008a2b000628d40028893145d00160008a2b0032066c0018a350c5a28a4015853f01b217dc0428a30800328b400b8a3500221fa43188013000a02a400c802101b2035c1f8804714661bb40488137031a048c514873d0d2e027400485b11336000451880f101fe08840bc8134804328cc5188017146a0014013832d004a005c4c98021036e006451a8013000a02a45178395031e244c4f18065022e018c514837d0a9e2564289847d029e208410388d1105a214c17c82510111009e517839500ca045c514802701661db44ac4027802e28d4318800501520064013896f0f32107c39e402580320ab400b8a3500221fa43188013000a0cb42bb8a3109c60094014803f0c2600c45188a350c621994037854d09f21adc4878a2f1326045c45a88b3004e053411140318b5e19cc47888fd145e264c4f18030804b28d42bb8069145228c421784310152039c3c385f50346032c517802508f1011e3b68196802f28c400b804700aa1d94514869714650156023843d002e081c29c84231465011e00b8019008e034c06b83f70b62001409180010b0614e4103800300aa015c5178005024602a4260876d0f2225bc516405780ae28ca02ac39b11721e0c0c68a28808f14e4002832d06de0ffc517804700aa17e4039834a80ab0dbc209800501520a545194047803214e41b78413065a0ffc00280a900260ecc22488d5052a28ca012c76d12dd00860cf8024802f000c04840118022203c5194011802e28bc51880651452278c008401780ee1d943f280030dda015413540138026203c5194013912628ba002c013146a005c023876d000a23ec1d78312800b)) (q (ReplayFast.packedGroup 3 0x244c4c9840d000d002e0018a2f0e5a242c516400994620eac1558a2c800b00145188a2d0556252c4a6863a800b0004515820d0c6a0064150853b051a06ac0d682d100ae28ca000c631145a28bc51980030002244c00f8011003e28bc0018913000228cc216800b135e00640048a27055a0c3c00280c50a121f943b0803900c2241439681f711220bcc19385f10b361bac0558041001a121c237801b0966011400e89148023004429d883105e62412008c011000900360048a27146614240018001085a002c18789af145e02942508005018a1f941998013001a007401a811f0029007e0028207041a004200ec00d0026) (q (ReplayFast.packedGroup 2 0x9a002c0010049000e3c08001945a00040018a2f1062222c48982908003000c0008a2b041a0014003853b146610b42848a2f10fe28b2003c005000628bc0038895121628b2003c007145e0014004884300c228cc51886f10882239415a800b064e28b401881e51022003a003c009108628c45178a2d1016) (ReplayFast.packedGroup 0 0x28bc0008a310006001400b40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000080008000000000000010009090000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000080008000000000000010009090000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000080008000000000000010009090000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 76, 79, 84, 87, 100, 159, 175, 219, 230, 235, 250] 0x400084008000000000080008000000000000010009090000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
