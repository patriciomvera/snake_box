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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147e2588d2e8a3b12c4696451b896234aa21bc4371891146621b8c468a0f10dc6224505886e310a281c437188111062208c3a89ff110461c44fd888230da27dc441186913d62208c3288b7116c60e44f188b6306a277c45b183113b622d8c1689d7116c60a44e58016303226fc495176d137624a8bb489b712545d944d9892a2ec226bc455172911e623c8b84899f11e45c1447b88f62dda24bc47b16e910f65b38497087a2d62266c49716a90bde50e82f681572884055405594420152265c90516022422263c89f1262240a262c6310f6d13061b883e6897b128425dc30f067512e6346868f148112c669380031a5112ae4aa895707dd1296513870f15821c32243c35b07960bfc1e14475971a2e3c04940a98bf602a4514445b982210046094441985e30c40b6c6c1145205b4519443b983e29f4610419d989631340ce86d9144d10de61e8417187d10a65fe8bfb17a229dc5e9411382262f9a005c00b17ee2f9c21a800b091612545fb8429174e2edc5e4800b092a11545fb842917f22f7c5f08bd117a62f145da84a5174910d65dd8a73177910a65f38b9d14ce2e7a005c4ab086e12545dc848b1756121c5cd8479171611d421a843b0882116c214800b1da23b3c58d400b80162ca2214c429166d116e22d8b40888311045a7443b88762d7a21ac43516dd11d623a8b7c886f1254245845508f211ec5e68bcf177a2edc5d38ba9173e2e5c5c28b77096210f421b8b5716b22d4c5a382e7168912c65b3866716c512ae24a848b08aa2f8c5f28bd117a612745e48bb7175212965ca8b8d14be2e3a24ecbd317a22eec5378bbc892f125c5a183f91689125e21b8b46892b2eb42048bae891711542438b9888ab122c24a8455087a10dc5b48b6b16c62d5c5ac8b53168e0b945a2449588f62de2245c479170d121e243847b08ea2dea243c479171111ee5b8840716e511e65bf83fd170111d621a845516d910d621d843516b910ee220843b1699110622d8441167d116e22d84751d9e3b3458c447580162c9a22dc4291669115621a843d16b510d621d8435169510ee220843b1679110622084551d9a3b2c58b445580162c92220c429166510f621a8437169110d621d8435167510ee21d843d1d963b2458a443d80162c8a21dc429166110de21a8b39086e10ec7638ec5162110ee0058b1e886f10a45964435886a10dc7648ec7162510de0058b20886b2cbc214ca211655002e50e8b1c8013002455f800a884f002455e800a884b002455d800a8847002455c800a88330024558800a800f002454d800a800b00145288006882f00145278006881300145268006880f0014525800680070004524800288030004523800287fb0004522800287f30004521800287eb288c50f8a3c87e7288450e8a3a87df287c5118a3887cf28745108a3687cb286400543dd942e002a1ebca1500150f56508800a87a7282400543b7940a002a1d8c9b700150ebe4d9800a875726c400543a9928e002a1ccc94500150e4e41080068723207400343859032001a1c1c7fb00050e063fc800a86fb1fd4005437b8d9e001a1bcc6cd000d0dde365800686eb1b2400343738d8e001a1b7c6c5000d0dae34d800286d3182c00343658c0a001a197c601000d0ca62ff8006864b17f400343238b9e000a190c5cd00050c7e2e38002863b170c003431b8b82001a18cc5bf000d0c5e2de8006862b16ec00343138b72001a177c5b7000d0bb62da800685d716cc00342e98b62001a173c57f00050b962be800285c3001c2bd800485bf001c2bc800485bb001c2bb800485b7001c2b9800485a3001c2b880048573000c2b78000856f000c2b68000854f000c2b58000850f000c2b4800084f7000c2b3800084b3000c2b28000848b00242b1800a845700242b0800a843f00242af800a843b00242ad800a843700242ac800a843300242ab800a842b00242aa800a842700242a9800a8423152c00441e38a9200220e9c5450011073e28f8008836f146c00441b18a3200220c9c4bd0011063e25d8008830f12e40044185885200220c1c42700110606212800882ff0c94002417d864600120bdc321000905e618f800482ef0c740024175863600120b9c319000905c618b800482df0c54002414f862600120a6c2ed00010526175800082670ba4000413185ce0002094c2e50001046e170800881ff0b7400440fd85b6002207cc1870009036e0c28004818f060c00240c383020012060c17f000902fe0be8004817b05ec00240bb82f2001205cc177000902de0ba8004816b053400040b382920002058c0c3000902be0608004814302fc0024095817a0012048c0bb0009023e05c800480f702dc0024079816a001203bc0b3000901d6058800480e701ec000407180f20002037c077000101b603a800080d701cc000406980e20002033c06d00090196035800480c701a4002406180ce001202fc06500090176031800480b70184002404980be001201ac05d000900ce02d8004806300cc000402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28a22b2ca2b0546182a272c19b0c151376513815b055a070226bc6a90d5a289c156803f038112762d685af0681125637a86f707dd11262248a32891712b4366445b87f2161222ac6f10dd20fba0adc15b0aca289a220c993129e1bf221dc3cd079228fa21bcd9706ae3662089c907160a240a005c43b0fea10dc2208479185a116c26e84d7001611542458495181a2fec6078bbb093a044c5de8bbb17fa2fec5c68b8f01de18ec5124113972a2ea40898bbd17fa198c5cf4113976e2e945da8bcb17be044c5f944d789ae2f14272842917b51376272842909ba2f7c5fa800b181d1fd60ce8c56887731ac63487f518b210ec62d47f588f230a427f851909e3067462a447989e21fd426d8bf508f213745f047f59816136c5f78be718122ff453c8bfa89b711e45ee8bdb093a11ee21e8bc088f310f426b8bc6887b136c3fa87f708f211ec3ec843c8fef11d45c947f58d322e8a3eccb630b5e2d823eacd19000e346a3e6cd53000a35523e4cd61108a358a3cdce15083e385a3cbca2d146239cc4d08e708f1728c474986c11d211be675984271d69137e75d80091d79137626b8bcb09be1a642458ba689af137437c847509ad1be634c8ba4833b312c0ce8a2b0df231323c4cd4714660c446a2424d849a28a23bdc03907de20dc4814777999e09cc6684773946a16a401c89cc8d332e740548b9e8d2f2fec5fe86990d2e0fd23b8c08500f91d6e5168833123a16344284755946a274c4ea88a70b511cd6516891d145a165c41688508e5f28d44f2875313a51cb6184832b05e11c9e09c83f28e43261c58189808e37177c3bb471782da02a43bd824c8e2b395c22b8e588e2707f451f465d9452144c32e870b9452194c383c09f07e5197651481630cb91c1651a89cd160e274a260c36d0981095e12b8a288dff02c404a82308dfb260457589888df71b0451846e38c621b3e3f4866e8d9b0c3c22246cb929625341f746c98e16289a363c41d0d8b013c19d46c3946200144b984628d83279c51a46bb8cfe0fd235bc7c90562289a32fc65f14491abe53082348d4f289c0c88a2702b2079c0e3469f84ba056411b469d89ee0984119469b82d209321eac20300f90ea61d4838107aa2902347c0d101aa0f9a346c491092628fa336c41f068919ae43f888907e90ca633983290cdd199e51980bb01f2112a146c28d052e2a643db466192be28c232ec25d04a9194e12682530176193612f83f28c1f0234083456f889e2a04224456b874228c44f389d2807722a431b8902807322a42b5402b905a0fba013c03b144e28b4030802b004a183c2b78039144a00ec5138653004a183c0138a2d00c200ac2dc8477067d15be2b7864c8caf229c41689048ca728ac3e2803c8c831864487463d8c3e22a4482461d8f361e5c52045ff894219022e4ca2b0fce1d943d9403d94561b4c30b856c804f0094307802b00c228cc2b489a9004a00ac030860f146615a401d8a270b5a009c51487ed007a1cdc35e86d70e6900f6012860f0056018451985690b5a28b401d8a271332009c51487ed0072289448e803d0c3a172431e8937104e17fc32745c98072289401d8a27004a00ac01e80610c1e28cc2b48a2d133224742e4867d0c32197a328c6430cf5193e2a48852804f0094307802b00c2009c326c5691465184e6428c9a8aab333c1318cd0804f00e401e8027144a28b448e80290076289c2aa89990c261b5c1ba4641861e0d1a30eca25145a2474309ca2d144a209c30c88530cb619f42a4460f945a00e451286088c1b247430c85b48b6327d42d845e3923a178a305c28d1455182630c841f0826181e48e85b48c0b1b6c301c6a90d410c9619283650ce9180674084231d0515563e287db0aaa17f451545ff864a0d9433d45fd95260a322fdcde507a2379a2fbcdbb1b9917a671084191c45179e4d4898a8ba73a742e945e58f1228a22f1c625104e241a2eec4a9067d10962128ea68ba7109475245d18c32196a2e7c83110a1172e2e586748b9b28b41c88393109d0a3e515828f151e0a2a2e5cac70ced172651685491052214a2e3c80d14610dd6513870b06ea1c222e1c4a10681170630985d48b7f189448445bd8e721cf452044259d42109475145bb923a186449d85b48adf266436b856e8b7314fc2c0c91d104e16022dbc76f0eda0fba2dac831120d16ce3378ad30ce116c64fd8a408b531dac3b483ee8b471b5c4c5458394521e2457a87808b0318642bfc937120d155651587db0aa915f6513870915c61c1a2bdc9f313f229022b0ca250f8a15822bcca2b0dc21ed22bbc28f145515d656f8a2d0d520fbc412880110a10a2e1458a2a8ae7112c550844c8ae3227c498890c8adf26a441489828adb1fa43d8456b914e0fba2b4c343153e0cfa2b3c7651469148e21285228acb1adc518429594560b2c14a4563852a28aa2afca270f8a1b842af4561944a247431286588abf289c2cb89990e111576200875d0d4e1a822adc9e9139d156651282a10102042a2abc4010d4e1b74350455583fe0a522a9c3cf07960fca2a8c7cd0faa29022a7c9d31469152e512808d0542042a2a4c87710e20fd22a2c65d144915064968933148114f646f88e307e914d63308a248a6704b409783f28a6328a412b8a8304a50d8e1b3836307cd14a604181068a4f3b0c76944b1896234ca290c4b11a61) (ReplayFast.packedGroup 6 0xff40688083042e01f225bc74103e6202216cc40112a61db430242d785b20b5a233c4b708cd016625b805888cb150c23240578a86015a21ec43d119d125e21e8beb092e1e5c60144eb887a13ac37c8bec8c0318043c549199ca6399248bce551cc5245671b8e4691ef38dc72248f59c0a1482478cde31be923b66f08df491d736ec6e748e99b2636a2473cd951b5123966ca8daa91c3141c6bf44b199ee12c246fccf9096123766668ce091b3332c67048d5999a338a469cca31969002e0058c9291a3002c64848cf97d613aa21ec8cf087a2f0a467cbbf17b1137e75584de8a333aa426f44ff9d563aba278cea91d5d033e0678c7a899b033c63c400b819e002c63e4479899a318a067c8cf09e2146427f80cf08f230aa467c4cd18cd207e2668c6489bf3ab426f44259d3e10923c5ce8f0f151e6e746881e8c0339bc30046999cd61a62290ce130a41147e708851e8bd3383c2f4879b1c3517a62f48e26919b374c465cdc1119336c4462cd9b100b36143e6c7891ae1141e6a185068a0b350428244fd9a7e13f23e4cd3b09f51e2628d87c90f9a34e43c48d488f9b1f346ab47c98f923592258cd09096113b668384ec89b3341426c47d59a02133a28dc8c30a361f5467f88051a1d1f563ea8d1c918733a4460ccd3117f32f445ecca7117732643eccc830a0731bc27ac19d18b913ae6008496833b1e5c0ce850309ea308c5ff84ea833b0674627479797d21be65df8bd488eb2d4c23a452796a211d226fc52709be1be475c44df89be3b02293c5270f2e1be475b479789be3afa300c6011cfe1e5c73b46018c023a1a34cc6991cfa1e5c73a46998c023a12290c5210f36387a290c5e91c55147e28f879b1c39147e2f48e288a3b14743cd8e188a3b17a471245078a0e14743c48d508a3b1f346af45078f9235b2282c5050a0e1e246a745078f9a3572282c7c91ad513f627e85050f123532282c7cd1ab513f63e48d6889f713ec27e87891a9513f63e68d5889f71f246b344b1896213ec4028d1689f71f5469244ed8a4213b44028d1489db1f5469144d98a3e13644028d1289b31f5469044cf8a3a133c4028d10899f1f5468f44cd899a141c0678c2709f913360ce8c52892f125c28284fb09da309224bc19d18a111d626c869908ea133c24b84cd0fb110ce2198a32916f254c355875d0d41194e3298a28916b28ac0cd856491670ff4040807c916328ac3f487f0915712bc4c3472d80061cb2357c25d02b21abc34f48a3946626ac3f546038802180a1eac3fd07a922861fe808306be01f22e0c3fd0b810b5616482d48b9b28d44f28951139d13be1c88a2d072613bc2e6489d8e8207cc5fe8bfb0d161a14404813d144922661e08aa107851dc606e83fd01460d7c1058770912f025403a83be912b01dc05783be91230f1453283be8523241456d890c838b28ac3058a850521070e51381c314f60712062c409018911162228a328f0f1e1c51447838f0628a23c2c78514511e063c08a288e231c4451347fd80061ff22a3c9611461109e21385468217042c51246598cb2289232dc65b14491ece3d98a2a8f5f1ebc515461188121842055c0a901550bc600182f08b8b101c2e2485990b228b242bc85714590546200815088571064215488f87fa01f2082c1051449043e0878a24820f041c512410982122892086c10d144900de1fc8036864f00141934447888e28ca227c44f146511362268a328897112c5194189882e062225fc423097d07260e48a26911b070c5134885838a289a0e3c1c7144d1a8620086a084a30944514425384a628a2127c24f14510b8e00382e284ab0954514488192c628c243fc96514611c363868a268e1f1c3c513484f909e28b2384c709144d21ee4b38a3090a321445164879884e284a42ac855145900260048a1a90ef273451a47b58f6a28aa43ac95d146121ce4ea8a3490e3274451a486b939e28d2433c29114550a4e1498a2a8bab0ff42ea47b18f6228aa432c7ad14551536004854c90c7114c22c8a3e903b28a43c785828b37289c36b89990e1913be57e885488f728c44cf86c10cc1010e0218a2d0b36289a067c4ef019e30146038bfd17f610a423d80cf180a136e5fd868517f911ee512813517ce2fac5eb847b086b2eec31a8bbc819f207426d8be7086a136c5f38863103a033c23d8bd9177e136434c8475099e125c3ec84cd16a229545a9486389b62f9c40e8a2517a62f5c067847a886b2f445eb843508f5033e5dd80cf17790b160ff82c5052d217e51587af15d21eca0e0c1c1144d216e195833107cd214e5198513146605ac24540e381c6037c1f3483f92062bf4484483998fe1cfc6404823801214dc2a64821930e2bfc4bf47d98fb22d9226dc4db17dd1e2e3c58e96903f1e2c74a481d89b62fc223ac47517211a6634c8ba09037214c51648199cf239ec40bc4af146520561fe83670ee11e56667879519a11e66667879919a1204e48e8657120a20cc1f74811908a0cb4482480d8fd2168439948098e8a07ec1fa800507e5201668682c91a151ffe66e8cdf199e33446618a9719751fee6cb88791b311fe605480a50eff1dfc51447f78fd21eb23fac00306b61cb23f8c6310f591fae187844e8d9b05a43f28a288d5b28ac0cd829f0525198e2548191091d18ee2c788508b0b1b7437283ee85931fac51582c90fe2))) (q (q (ReplayFast.packedGroup 6 0x22ac5194b2b946a1d944fe8876965327a42898b278eca28a2592ca2b05420712591ca2b032a159224bcdbf0bf6125a590c15b0d6a08da58fc53f12112c7651581a705860a4a58dce5715ba396258cc4750a4e085c41c8612962f25244394b15855a041a589c8330b3b244c48245878b3a161c22d4b11810e097c11b4b0d8586158a584cd8b160f35bc6bb4b01884a1e6c2e98b00960b11845194b0388260d641dd4aff883e24dc19d44b5895212d4418898993262622468c7c5011a2892401c8030cc1002e29388d1160631b45338aff00152c0e266800a94cf07bc62c4a3b9c5a25647174527983e056c6104475945a11d45338a250b32149a3c9ca3b14591a267058e090f261a245124b019d62137a57fc479019d2bf631585f30ba92bee250848e95ef18bc576c5a713612bae51280d5054600fc0834ae99072316a573ca33061e2b8e2508444808f011c01380368917122c5194add92ea25cc1fa4ad98816103451f4ad3834e06a44c04ad1923e10141484acf8c5617cc33c4897944a26bc5214895912e22540874acb815217e41df4ac987de11545624ac7883e24d41e24ac58c5e169c22d4ac1860e0f2c4484abf97fa04d45fd4abd946228b44038859072621d255dc40507fd1ace51886b3157320043304ab58c5618bc1f74ab3809e21f601f803685db0bb418c867085cf21f45164147944a102c0a3810a85cb0b9c172866e956328c451683f51306201c1c98858955f27f428a83c493ff289433f859313fe282e564865a8d0728a42f68a0a8d031a043418a4093ff27fc5124aad8cfa17b433c4aab945a215c42c8599134207022e0c5f30b812a8e4cc85a2953f28ac0d382cb051d26864d08a309537289c4cf86b50af90e1640d838510a11a8e1f784550d721a8a54cc30b05e12a464c98a30950b28c417a8a818cc224ae4c98a2c8d1324ac51645b38bf216ca03fc09900fd1a1e3448687148129f651582a3033615da53cc7370d7a1cca51cca3910b129de1a683f2812f025c03f470994560b0c3844a738e6e0fd2537cccf0f3a334224bcdc7087b37646f64429887a10a424b4a6b8086165c08342e3827e0b8a533c527008611d2532cd771b151d2663f87491901297e0858107112a01741f94a5b9cae25d472c4a558216017408341ef98fe07bc64043d99bca0f646f346a389561a8a528ca3308922a7c2264a4f9c7a3932526c79f07e9292e63f8745190129266528cac903b20745144a47999e1e7c668436f8f0a0dbc3bf4a45861a111240ec6bd1039290e104820b07cd026e04d80c4947b31fc3a08c80947734d42e38d368f2738242078e0a8f1b1e343c94a39958a215a51bcbfd17f628be09e814307e5288e35083ee8d470fbc35186a08f271e4c5204a219bba37c218ec31d05de1cca03fc07f111d287e51582cb0e13069c145431386260ba433843158e120c543874a1d8b0a260250dc86307e528664d38008942f0bbc18d8670942b1e441fa4a138302042a508c2cd147d283e36886d507dd28366568cc294171e443c24a098b1e0fba49ec93d0bf216b433749ed944a28b42c9881b13da0c6c564865e90fb201c43e8854940f17642ea4a058cc20ddc43d4a038b2a206c18e86c88b13162422d437b86f60dcc3c34a018cf22b3c339431790a20c5c42c49ff8b2619fc32f49f78cfa17bc33a46f38dae1bcc2b28a2693e31f144ea49ed86360c5c32d484d944a19f42ef854490972134425887a81a7034c06b83e693d70fbc4dd845a93d3145443b49e78152160a4edc0a9014619ba4ebc7bf13ab1b4c3db49d3876e290208ac0a9022a19ba4e8c76f136626c42db49cf828e051451f49cd8dde066c43247b390ca2b943d949c58b1a116a4e1c6b7053e1eca0afca2904ba057c12b49bb8dd61b9c1f749b7882a03341ff49b585860a5a4d9c6df0db60fba4d8c58f08b526be01f860e92b3256451a49ad82ae25160b3815086e30dc4069894493571bb44d4897e930b28a412f809f04a10cbe19783690ce9260e518887b10fe201c35983f4872321fc1c8866092f720043fe4979854203640ff8296886710cc518897793ca21aa12bca2904aa29a412b49678df621aa307ca25055a183a4b2c30d05e1258e3f38a2892c30b24161886492bf079c0f5855282cb05940a8495d83ce07ac1f9494f8fc21eec262494781ca10541ff456f8ade28ca4a2c0a5010302041ea4943944e0ab40ab81c0928328d44f1893b929221aa499c333066a0f9a496cac3144a010c48f860e924f25444a983ee901f254440787fc924b055c117491f923e28b2467cdf10bf5233651586eb0c722192084ca25021e297408448cb9466144c0b48444919338ec725451d9c62383428e48c59bd237ea461cdc31bb523066e18dd4917f36746d948bd9ae6361a3eacd731b191f263ea87c891773354675480999aa33c2281c503197d20166548cbe8fb332a466244f589ea326a0cec19d18ed1f3662f8c768f2f0674638478b98be31c23c4c789119a37aa3c4c51b1196375a28dc51b1192371228dc4fb118a36d227dc4cf100a367a267c4cf0f9a3622267c789099e13ec28d8d3c8f131e246ba44cf8df2133c4618d028df318144608cec8c0b150c45f8cd68a87140c45e8cc08a07140c45d8caa8a0713d43ec8c9c89eb085c2818c86842f067427a8c72833b13ac0ce8c6080fb) (ReplayFast.packedGroup 6 0x2d16667826d19a10e961d18a6107492d0e27c8426952f107c49a8553113129c6515860b14e20a4a50ec9e311ed23764ca8a1c91ab237446a8ccf19a2331c65d8a9719712c5e51889e50cc12c361b08359107d274e4898893121d1966421898086cb196c1b2865887bb0f744e943d38cc20f4c44049158022005c260830908260eea47bca3510d62bd443946779456069c586431b86360bbc33b428d851a1eba344c68912291486290891489fb148447b44d989b213f2266c4cd19192c560678c8e922b2d0c48a45e99686390a283c5e91bd237fa282c5050f26141c6c04af78a0a35f23edc5051af517a62f48b448a3f380c28f42b581ce2efa158c2b1144e0ad43ed8a248d971b2c5e341a58c2e06920aec53f054203640d389b48013269c004415382a6057236ac6d515ed2ace58b8a348193032455945918b1a28942c78591162a289a4d6ca33061e12bc22248a5826604a41c383c485eb28b417a8a9110b11bce37686f2901f2294407418b831626b254cc32b15310c6641a831894c7229c53147159cae396438a8b9885170a2c51541a38862068a5f5c4a7059a208a5f4c7b314551f3640f87cc97cb0d64209830f07852f8e1ad83c697c3210c42083ee97bf27f44384bdd885e10c41f34bdb8eb221aa5ecc9bb0f6d2f5e4f18a3497ab1f943b289f0979f202c5164a99885e2a625e6ce010a3d2f2e2d6872a9793014401b4bc787de115435f874f0c292f162558876978728b44cc859710a12f064a489e310e52efe07483e6977b0e141fa4bbb81b2044230ac6ab0d410c662d3861485d70c64175873297730a841194bb7821a29b40824bad975a28c227ac68911ed07be10b84f50c2607bc636407580ea01e411942f78b8e0bda5dacded17672d146fe85e8976325b472c41f198fe07c46404095812a02c4119408f811e02841194a738e7629ca3b1c7e70f6d1d863b1876107dd2ebe1bc83f48137008400f80190c9a026a579c021003e28dc26d8a2495c320ec49b89028d6f28ac35b87b115e61eba553cd97154e36621aac35106aa28fa462c8c50a3900ae419802a8dff05ec37f83f295ab24dc33747b59456219456a87b48f071e145708782975b1ad44ca8660975705ec1f94b85845e024411a4b6d9466128c2258aa117092d2e5128bd31695189e3138b6c95af131c56b85709753243456b890280131fcc004409b8a66026a326c25d0c992e9e51280cb0a9505ce222817308991e865128405144a035c4d747318e6e1af43984799999e33443cc87a114812e9651583ef0b6e18dc4324ba38c622e823ffccdf0ffe32e4661431d90360e1418e83f485170a4c536828a9743227c49a883e973f07fc34e4a9d86822a7419f40e181c200da2cec8930b392e7621789648b170f9c347803688b716ac36a858b08b52e6e5378a4707e92e6622e8a3e8d3728a4289869a81bb03745c84b97856a0a842b6c56d14552e5651382a311191dee3bd89029727018403281049723028c4474b8f86060c9a5c6cb431c81224618788908f871f0c4ce8878971702345c04b898cae241441985b6970f28cc2518444970b28cc251844c9707117c51949458c7218dc1f741a3834625125c0c91f12260e8243ac15b10e92dfe1e08a9d077d171e2e38a2c94bb0e9452e839e96fb247c4824adf95be28c25bdc7c516f3055c5134b7795ba101c1f94b6196c228aa56fc54715be21ea5bac16708892dce26389310ef720f43bd4a6392a22daa128ca2904aa298c1284b7182ae0ab41174b6f8c4a2db648e890496d720b44bd4b6986a628fa0fcc1f503f210ea551c83115452d9e4cc898a9563264c5584ab994620fbc4938ab896cb19b45b1c631107d158651285970ac12d863f288cc924b289c35b815700bd05760ae819702a1145e28b854e8d832794360808d12492d7e1ac80d903f7104c55d41f398fe32040f981fb07e52d7620e8b5b814e0eea35dc67d0d752d660e080bf11192b363398acd0ced2d5e48e890696ab08bc060823296a716b4339415582aa05740a84b5182fe0fca4ebc7e913ad2d3e41d8a3a969b0284047822c833306640e04b4b885213ac55f8be6969328c4400847a968f0e6c554839c947724dc318890287c7247c20f83e3121915b6318856c91eb28cc222844f0172286a470ca2b0c4a217a344c68911e9147651d86890a3917a634485e8903f149c40f47c98f261f2227ec79309f914163c9850491a71e4c47044cd8a4e133223cc52708f1067623a85270339033e29380ce8a3711d43c985270a363752267c5270f2611d426745038a4e11d428145438a4e11d42a144fb88ea149c3c984fb1b651e5e23a85270f2d1be629384750df1181623a85270c0a33aa27ac52708ea13d210bc52708ea085a275c52708ea13aa214c52708ea10a240cc00b11a5180640c86008d33206434c49159476245247bca3b11ed147e344851e8a431a247038520968b28ec7194b43947638d2494c92910f12d060b48150967f18ac4548902967b0f9c260830d077506963e08b3080bf070402f81c6834306840d283e68fef1fdc5154a7594560a4c53a85628c2b185437889c4967706ac0d683e69673155466e4b37931a26445204b35883e24d418783ba9667289c151819b03812cc63f486ed0f6d0c461888a32965f05dc1f94711944e1c4456f86c8965b333c1388cd09157)) (q (ReplayFast.packedGroup 6 0x60e0c186e105b225646818baa85b328c406c8183146a33b44ca82d9169e20ec1c6c8a7115231a216cccfb09420e341d6830f05b202bc05d80f908a10b661428cfb0c66060c37084a104fa0a041d68a3505b20c3c068884510b610040aa8a2d015e154c01a833d083e1b5463d42d9861e0d1433685c3076a16bc01a8a2d106226c463d83cb05b21afc3294cfb99da060c3708bab9462265467440af815e01945d5438d830628c43708995071a1c84674c98119c50e361c68ce3906228b21c6c18301de0eb46818a31132a28d44a486e113160a0413a8633135a275c11b8bb901660e343fa868e934328a40b58256875b060c64b8a310a2628a451a8515075a1c864a48a34875b27a445386d10ee6073e36a8a2c830726840e78a350a2628a41d683b3192e2a8428785010a2a289c0c180f101ea0a0413a8285027e018c446868d146230a44a48c4d0dda338c3908ce89343073c51380f101de0a0413a828519c6154c0ac81c9018e08da0e7ca31039e256468184af925634120e7ca2d0c66036406580f101e60a1413a828904fa28c451a83cb01ea03bc1878a27015e060c67d81cf1a020fcc5c980350286018c44689a119fe12bc3f48d07083e24dc1a18845154a2622683c83f0ce622a445385a71376249c4554cff830e1fa467f841f126e0cf267fc9a1028620fc3398cff1152169c24e8493124e211437e4d05945a20c437e4d03886210bc347498992922622680c0db0186072267fc13f147e33f620d854c99f733e4250844e99f3252467bc83119e3264c37e4ce38a2a144c5148ce319db28d46074ce38e5e28c22b5c0f301de24dc20f8a3519c628c467489490ad533a651880af079633a4675c949183933a607980ef16aa2dc41ce83f30d1e2e4c01a81310685338e51a88930e0a33864388b0f1461325e2898b2714692a9e5538d82992b28cc74c85151d351ffe66487fe9673152433584a1065a0c3c20983448a8b26ec3f487b68a6b1514561853484e309c413683f28ecf32541038c96841f28a465d8cc71671081e1078a2b0ece081c5144cdf85621ec266bcb8d1c9d335641b883d07dd33163578cc499a722f4666c8bb0f9101f6052835f00f9116e311883d08b5332e46088c4998b19341f9808b046d29a61e18a690789330621a8839144e07cc57981ee997f2ff45fd86950d26290250cc93914312d2e21a8be709b6085a275c43509d62d2a65ec7db1b1d32d6417883507dd32ae1f380a5077532a6518899310f5329e1c483c489d7136c27546d590661b524dac1a7136932760ad86608333289c01f8198993716ac4e24c99944a04bc6324b5b8a262d6a4e2c62313892d76187851316b9324e1e7809d113132460538aa8991f136466c8cee991b1bf4548ca2d1521321e1ad83e6990b2ad45704aa987762aa41de4af195e221da24bc4971765320e2a98ac1078202741f94c7d83fe29d226ccb1509b11f2658a87c889db2c5427648df962a237a258cb150961133e58a84ce89f72c5427d4c7b81b22ffa578caf110e531e64ec868098ef05b42234c738c3224744874c718df621ca637c513013e0efa635c35b05fe0bc2634c9a908aa262a633c0b9016e071a632ca2500820422631c6bf116d318620f8ac700f62eaa62fca2b0dce22c2038c06b00e20eea62ec6d51459315e5aa855280f70f1403d83ba98ab14542a74c53853e26d22adca351126156a628ca35113e21da4a6c2b9054e16b45fc4615929a1852524ccdd0ffe1e545244c4f8df627941174b0597062c141f94a6d8b4e1882384ca2b163a29b4384474b98fe1d2c6404baf8aaa33625bbcb0516ed1c3e18a8baf0e1d24f63f6893c989b26845164c4b9b2e366421b8a7698932e243b6894481db1eec3e38a4080af015c0764c47800a0fd24ebc75913ad2dde5c18b76988b28cc57184a1188702f4227409b810e026a571cae314651b4613d82a70da21aa435f8c249883254c3014c3f946605ac5c3426184c2096c51f4c2d908630b261ec8311877244c1484c39932a22aa128ca2904ba058c12848ab894222aa52bc34514ae0d024c7c98f186f26944c54c358eba1d7c1f74c339b2e19ac6cc4c31895a014c19d46a18d7e1a82617c8310b3915c641d8570985b18bc5df4c2b86c221da614ca3512922f1a58accfd056233ea067cb15019e2a2c63a40cf819e3232545cc7f19022a2c6364c279b5e36b41b046218c422712612c9271445308e14f80e503360b12610c6fb13c60e8260fc303078a05ec1a146918d161a441fa4c1d8df6153a60dc20108622d0260cc08d055a08bc546822c982f289c02182ad0391305602480330391304e5168855125a2162608c967181f25245184b7d880a2df24b1c2c9052e0a3c0ff8962981b053c0b883a282ff05fc0bc83a29817244c48f8b8102ee0e72294ca2507ce034c294430186020bc2604c8330b1103260cf80c88a8f28c42a38af910fd301e314862d07dd07b60f681e9147d30161f9864d0116300e047809500ea03122feca2b0bfa15da600ca2b053e290c3054bff8c6a00e44814bf988aa1caa4dac1ff13692fde30b87b697eb26a42d14bf394560a84347860a8e6f289c39b86b10e1d2fc651582a101b2182a5dec36517792fbe217843105692fb611a8a6194c208da5e3c89314392a7e51580e5153d2efe44f893512052e66513829f0d4d) (ReplayFast.packedGroup 6 0x2026667827119a11e6e0ab8150808b10241fa4027804e0112070c8310de2326a027c04f01c11d463a885c08f2728ac14d8789857a15da3b3c8c50bf5174e3cd85d28a4f186428ec935121510d63b38cc083df1d9c21a81ee88eb309c21a8767162a14743c984750a4e1e246fd47a98ece10d458c4797984e22fa3c7cc2711d517de61385f6833b10d40ce451b984e10d43b38b150a35140e21a87670a05150e21a87670a851dee21a87968df310d43b386f88c0b10d43b38604842f10d410b4429886a10a2309c7670c251dd63b3881880171d9c0058ca3196d109664a84248ba732542e9475b984e36da39ec76719411b0e3b38c9e8d83309c6dc42a9855207a40e3469b8dda264c4a488290bcd011602280368cbb169c5fc46538f1e285227dc6250f6d133e3b38c27086a133c45f8aa709f50ece64a860116010e6e2aa8cb886372c142048adc83031bec0468b4681e705b4573403b8076338a077c08d189d01d60ad8546807728d40468775076628c44a486c30ca603bc068828104fa0a2413a828500761ea43b28a2900ea128418788cb10b501d657d8c4d131601d43bd868f00061fd42db85c718ba1d6c1cd4075945219743bd868f06b60bcc4b2403b876603643198bbf0d861284329830f01a228b401d8b6f0b7624742c083611152229c4838ac700f612541e58c4507e601d42008a6d007101d6347885b0e5a19b41ab82f4807728b41d986c30ca628c407780d901a2032c14082750c660414021807510b61bb420080430c6603643298a3113260ecc4a48bbf0d861284187898b0076107c4978aa901521fa45988ac5131e26b401c88cb02da241451485e50efe246c39e403b8802036431989030076229c5644075945a09cc4c98949177e1284187818112922efc250830f126e2bfc3368033188a107c554855318c20d840c1886b0df603cc03a869a8303240c01d8b0d114e311418d8a2d132625245c98553074630842e38175030221ec42a83f306ee1b0218dc31b006631a41a0431b945a264c4a4830f0aa60e8c5bf8c210b8e02a40c0887b10aa0ddc277831b089e0fd42048b048ef705a44d64775876603643198bbf0d861284329830f146209d414280fb123e0a444838a2d06c222a4453841f126e264c563807b092a0f2c1c38c4507e61fd4347840100721dd4239877b067a16bc02489b111191dee516835700ce206c2c7888c8eeb107c336805b09791cf61be85b08d831024335469b82ea0fca1d9ca3112921b0c32980ef05020a2413a82850c6614542898c9713d2315434d8c1d185628a445488a7011a08bc5aa87e7092a056c26283b308021b0401c8a270b4e1c5e4d88a2c876702344ee89d9129203640658bbf09420c3c068868f10b61cb457d85c7189a22044c583ab076628b448e871687670ecc48f8387120e107c49c892f15fe0f0c52085af01520e0433c43b398420ecc2a98105172600cc1a347178caa2142361ca3112561bf4390469b8a2a144c3978a288ca728c46818a2d106211022b5cb05088d119e2898c3e88471aac58b43b9926e20ec48343ad84d228fa1d3c80909b10e6e5138041020909ce6178a34849b31344c04183946a27945ed4181985e0e8c51885c71292264c33040ef81de28d20a2c41f126a0ef2077ca3101de04ce3768113929233a449540f586c2224c1d140f38df60e9c1cd836111722412078c99312922602077c6ed146a128468180d90c66032c0778a2d1452144c18787e903062e8c465868f0fea04cc1df8c4500ee02a43fa82f302660fcc56381430ce903be51a8a2d0eca28c407886d501de229c368803881df032c31980d901e2275c3b2894f0fd21edc3e381831a060a140898077146202a418784a101e603bc068828104ea20fc49780f5158e0d6c3478155023616c4573844f1196108c39e816d02ce02cc055880d0b0608dc056879d0f3e09cc23386c307e9046e4388b0f185503d628a83b9184221c2078c24d01961fa43198765022601dc142828901b2340c51880a9061e12840c180f5050209f413a8a27075a046c319828504ea036406580ef01e203cc0c187e90eca044c6178a31075a289c5d180a9061e0a041b088a90742308427b814501ea145462a856b0ca6249a0a2cac7078a338c08a86750302106c2d3814518f6249c34684dd0d41046e41f811b0a2a0ee42b5411b883e289c07880ef01962b1c2a6835b0d1e2dc44a1815709f213dc24881c9139e046c03188f50cf206142d7833c8ca7169c08a43ad974602a43f487650f6e0c3c63183ad06c200e42d3866f083e2b1c51a8aa10a2614541e180a90f0a1dd462a8c0e875b279449d41138eca0c3c0c180f301de03643198113083e24d444c83bd06c214544f48ce082271d941878ce312062efc089836107420efc518869a849b032c3f4818301e603bc06c828104fa18cc49b85ad0cde0454329827b054e0ae42008a350d1e16dc186824d127a20ec1d6424d9452144c38b824d02d626a4395465381961fa406c89370c6616b43378653056e0c8c64246538fd2036449b86330b5a04540c1828104fa28d43bd83610ca6036431980cb126e335451a877b06c2060c07780f3022628c41d087e90b5a045449e876516fe1a6e28a8cea8ca72dcc514869b0a260b6434743ad926e28ec089836107420efc5188515124e307216cc30d077d)))) (q (q (ReplayFast.packedGroup 6 0x351e3f3876517ed276e4ed88a09a4f17dc4764cfb805624121a7c64d069e09825b4c0c907cd1dde6678cd10eee2024134834f16d118163028a35112633ec5164605946228b44cf8913101618ec25484131a8e256451a88eb13c6224c56f886b10e6081c2db85150c0a298c0268d269a8f28c451a889310a6287451449238f8e248a508c2bd1421280e5018a2c8a33327c28c8c27086e20246664d458cd6206a349cbfd0d262fea1b4c3690cf1330618283f28e1f1c3c43f4605945228cc187816b1982111a043c64d010e0fca1baca2d06ea18125cdca3513c62e6a5fbc7c517ed0d1e0268353068d2f7e51a876517bd34fe0bc8d3e9a871a3c0834cdf8592337a4efca31132a252433049239246277a0a0c14107e5350622e8457147d34f631889351a7934fe0a784469a7b00ac4e949df93be21e231dca2d106618ea5e0cbc1146934ee061822c96c724d45b14a39947228b2135c26f04d60fca443c887148134e60b081e497632ec472b4c0397c2243a1a0c14f02ea0d02043c0871805349e1888d270675161e2c383ee9a6f16bc029866e84af08a412b4d3585621f140834cfb8c6233ea699c14f02ea19b2698c14f02ea0cf2697c14f02ea295a66cccd909d934b63ce8c4704e1164e51285930cfe196a695c68502212f6e6d286c08ecf2f445128be717b6136c66687950a85146e28d87668a07150c2818795199934a64498a34979f2f3c4284d27945a209c42e88589a4b19a43bf4d23948e348659688de9a3f312c2048c329a3b1e2c2758d1b86322f4a310c7e50dda1882511c99d144534665218bf29a2f0ac42bb4ad58b5a2b525cdc92711ed17965cd84071011137e2f685e4884b109426f46218f8213ea1ecc3d9118916ae2d5862081c70ccc0718932917728ac16188ba9a1b2bdc6c74b778082070a511c99b0b61238e0548aa8909f26ec511480d832e1e6a09bccb9145232946368c5b17a213ac3c58137144917862f088e3118d10d60cb880c826f10d440281368c0b19ac42745199af235bc30244f189e21462470ca2b0eb21f044704a6f97fa1a445fd4137999a29bc5968b7717fa2fec34b8137000a20220c2c185147d340e214878a99eb369439e4ca39a06371a4e7cbfd139e2fea650ce391191251631b89451376318a645cddf1be11fee63f81f7190118163ea8c9f0eb61fec6c188bc8a8732941cdc543199a0e6c30243ad999e33443bb83ac96ef316c5138ccd0c0a291c46fcca118fd234e72b8b771cb11b4615c87690da1141646f8504896312c4282478f91be234a27fc4b111a5109621284fe89e3109427846c18d821e3a635c6c11b951cf63608dc8899b133439e40cf819e1cf2276ccf509d91b0e64586c28a2b14545194c61926a3182564cbe115911a8e61a86a28403080465147f18fe228aa58ecb1d14550aa61548a2688cf119c5194c23944a01040a1810e8237046c51a4a6d8dd629b25e3c53f1845275e31889d694330f3c28983590826027c18783c691d72f1c51a415d83fe05723a7c74f11d51d462ec87508fe71fcc50c45358a6a28924e2c83313891f261798c6a8ae715cc51941538862054a320c6410f910bf65fe8bfb1a1a28da178c2fd05e1345615882a30f5d314e0c68c528c0b18143e44d13811603121d3ccd9074d31f60ad822e917728ac14f8c7c8c27184c3ec46418a06155445d451f906224d432041c18086070221ec43d0a3d34460e38a5311091d6e6d1875a9a0735dc681493b8dda24ea4cbc9970fae24a2687c30707e525363f6894c931320c44c44c9b97fa2fec64d8a368b4b16942e24d079a0e1f22686c0050d21342e34b8b18975f2ebc51447f18fce1fc2684c5e91c9d0a6e14d82969a0f321445d4cab82fa0fca21acbd118b632ac309800508693416515868f0ac9340e6c58c9e99ff205c4a486ed104133ee48988311209253635f894c99e70d6421d889899df0d6421d83c4831309b40c44ce999e613b2670ce57160a3962646c83b12923232644cc890d85334e5258b9a99572f445128c5b144e184c0f78a3d0d2d13062608caa998326145824cb794861e6a50eca3512922872651c1571681328625b8c80993f36843ad4c2f8c6a30ba64dc4170d212e463c5861294f7010c42847b58eca1ed2071c0e3172108c61188a7b046532563098cae990b184c4024c7b86b20f062a983c08f2f334c3cb4c5d900a333261fcda10eb6371a613cd97069a366260fc80b1951306e404800517351d0663f8c8103e610243a047079bb22ed21e0c3c507820c0c38344d999de13625fcc613195e330a5a8c3c500f62d425edcbd1144a2f9c26d85028ab728d461a855a9757289c0f58061038501562d7805497470c2417846f98df21f225b9c0a90b950b062c9881a849f28a40538a2904c20b041274b679cae0c6c72c4b4f928a2412162c0cb05420b122cfc59f18112c763f487f715de1ec258ccd6f099d2c5645e879695c3036431a8ae0960320c44c54aa194561b843ac87ae8e17057c3854a1f90522d9a50ac7690d41253e513859713320dd249eca2b01ca287a14cc2bd05320a4a49dc7e50f6d176e63685da9217081c3b2860b053e28aa475c6e90d7e18522edc77b0bb50ece34c83b2917f28ac0ff8b1c90f716bc60f4819932620a44c545db8c262ba40f745c18bb617023a0c7410e8a0fd2406c1571835) (q (ReplayFast.packedGroup 6 0x26a405e805b16a20d62703c6ed146237cc51a8d2d1292104c703830f007628943198df7172325243f488171352269c4d2833b0b5e19bc33980a917222aa4704cc9718a9381e01d8a251c0b18cc0728e038c0e28b243ac15b10ea2c3c4404e0182b6313a3f0c7b90fc137fe4198ac49bfb01340f581e48183030406381c69b631f046d84dfb872617aa6fbc289050a338c1fd897f131637d66268afa9be728cc01d8c7b944a28d428f8a2c9323201c2f5414382860412178c2f305e109364ac846d0499248665a8cf090f326443e5892113ba21e24c3c9a5131a261a474cd83189623a24d5c83b1355208e4118a348eaf104c63d46658a2a30722ecca250f8222a42ec87570cca20fa6d8c5df0a69305601c8b6e8c4f20c4313413d827a0224082457f904e15fa2b4cc150ad2019c6d84df186120d0a3f0c7e109892b563f4863115a92ac65588a309bdf0c3c5194da38112368a6f5c3f312ba01045ca40f1906203c2522ca45146537a62a980f487d30fa448f8290967b144c59e4de7956a00ac4834b43881a2d0a54dca4317e11d8e513859715351c9e12c802b0dbd0616032817d0e4e0612022c749008a07ca2adc7650ec5109e45388a90072161432c418f9082210c2ad4185831e0612152c2a5084d208e4a488229bcb0c1c6efc3cb077d1c3e5138a310d6a26546ef85850e1d31ce49b882718e5378e16487e50aed37866f08a348c6f18e431b8927128a229c0c14de1924e208e4f28b0a895712ac51a44218842208a42bc81b15f2215a6a4cd4907410d5e51a889306ad30c620e830f1861377e51886b5132a0e4212ac2c90fda09522f3c83b0bcd376e1ac8da89baf28ac1508a430ac537562fd8dec9ba727642a74abb86b22aea4d8c0ef10e51b7e36f89b09a27027c6894d99946a252439740f781ee03ec1ce4d7d85720a9c0ad8c2514612b0e62f80388bd728b456188588baf00e451a45d58bae17ac2ea4c4394660c3c4654b11865a310a2edc4eb0bb51ea60ff82a1162107be3d481ef144d0ef618783bc9af7007c00c83610aa62dfa6b9c76512752aae16f82dd14dd291e2aa8a47145127ae1f785a713d52a2615887c10c1513362668c7f019e11e462d8c5915123202075ca250c3603aa160c2c1145920a60158d7c8ac320a42b04a3994722aaa6b0c27b1ac1068600881a09ab7224c6ad4a039406289a0d2c7590349352e6cc8a309a5b0cb46b946eb8c2e352a2d5c6eb0b5518863a68620961728d42a78b0b10d51e0e3c18a2895df2bbc5154afd811235ea4d1c8a915f9248e4d1892290d3107c43449e18f3e34b2064c3310191265e4f089969b9f007400c81f29b9b008c00f81f2877b144c1de4a079152281a6e5c043020d372637d89e51b8b02345b84dc387960e940a783c29b770cb46dd4dc194da36da6dec55314d136ee5168845146a36e66788a308ccb199429a4db7807231ca678c94919e1016e1a2805b067536d64a481829ac316a43504c799ac228d25c8c9dd18f1176e2ed8b90810f02341ce83a116aa05dc0434db385621f144334a1f9352287a35cc15b0d5608d2352c6b90d4a213a6d8c06103910ece72d8e8907652a0e519844f1506112a5a1c493168533ae5188cea8d9f171c64e462d8b4e18b43674daf8eb227942a747b58f6a28aa0d9c1b50366041a295c52b084d36b60bf8c0d08950c06179830095872b0c42a465b944a24a432d42c187ea19ac1604dab870a1aea577c7b115de21926d4c08b1b470f3c1d04b2b965628d26d0c2070eca1d6434f8a2881bb020c06e4d9f883e104c41f4d9d809a2e4c5524bdf946a227c595cbdf161e2caa6cdc9271469366635a89e510fd310e20984bc8463022c1184a5983fe0a7c3574343883e19b452c83428ddf066c3778a2a972331b45138c5910722e42252cc4308890de63708a2686ef0de41bb84a495fb1dac57e49ff944a24744ff4d958f920f9a5faca33061e31122b0c4ab13322fd2049c093011a15826c9cdef1765352652a85529a5f171c3308d49146105c66978a5d02f605c452b4d8d869209826c4c08d16e2040a6c3c3cb06062b1a5bbcb7707e52da621d8b808207216c5b441018202040c4464d8582b61ad40e34d818eb20fbc49386ab109d35fe01a810483b328ac4dd88b083af07640eb833a8b9f28b44c985ce97932894044840b027604120d0c1a1179133264188607120e28940448b80949332b41078cc91491329e1bf8ca69afb0fbc55a89b09af70f3c04e812d018916b62d785ad097935d628983c680f7104c187807a983f307c5184d73908a35c60788a2c9adb058468880c3088d35ae218842f01a535a6519830d085e119a6b3c51306e210d459e4c7790c631da5adc30d16b51d5e3ab85d49acb26544c046e38152029c371465b8d02196a688cd11144d2a9619e8aa50685358e51a803910d50216042888e83e707cc41c8a269ac31d9443b4d5f86c20d641484d5d840e1d642b2451f923a227c28f4d5b86c235661e58a5c9aaf28ac1058b249aab081c5924d5380ce2a726a8c6991943328472e4d4f8b2a1c42302cb4505f916763028a2d065a2114318859d1469353620e84bc86af28d44f18356910f00ac63948839106221a6a5c7e913e11b262cb86c894ef0eb41a4877686af249c435433f86ae29da0b7c33f02de0cea434c31110d20cea6a4c99f1459) (ReplayFast.packedGroup 6 0x62a149c2a30525062e0c584b097e31b5c4cc883113012f565148cbb0aaa23625d5c429103d2dee5148cb90f2a261a5afc30915fd2d3e5f0898a966f01c45e54adf823e15ca550c6e70fed1a565fe869517f51ed63df8aa082172894207810a8c4f1f943da454d82b20fcc2998626894f129c2a64a9f85920b0c5f44a6d9236241a461c8c31ba929863d58b889417169c3f48a008f731d343dc8e0486cb28942cb83648e8b31fc6408dcf0e8a2d9a4d5c25f079e344a4c4c043128522f61a583448eb7327c3ad8aa7117924ee6e7874b183517062e384228a571dac2e0440394621aa456f880107dd0efe04c83be855f13e415784030a552496156869e91671db43f48bf690f714fc5f8487994662f74573469d811a1a72437c9fd0b5221da3e5c53f16bd197e505865e8f3b28ac374876d0fed12ee40b85af10de12ea319c633005a21923cdc95712aa25f45a7472b8f3a098c51446ff91ca35bc3ed4091816202441d146bb84160824332c68f03430f9c42d803f034118f61a58d8c8977104c25d412f825e189e02081108bcf290c45945db831a0a522eaca2b0a7e2a7a2b4c83314d9127e3788843158912661b083cb14d1110e1b083c3079d0a6e51585b703b108d618482348527066c2fe4285815209f628a877e84eb0c24254823586560cea100cd611455077e636883919b9062e5248ce8829b0afc14d411f8932127c51f4119926e2cfa089c91d0c7903ae45485d4805b00b451940bd8032008460240938b6e1baa024c0330092223203dc5db100901a64ac851510e5015e3de87cb148100c637d89e50c9a301405b8234805b2e440168a351462128467f8a2c805b24dc034807b006237cc0168a3500760c3c5188b91083e1bb402b8a3507f6179a02bc057108a0cac6b8405780b60cec08c8011002a015a03dc031005a00ec5128a31050a2e443198069146a2524187841f094a111442981df14522bfc19e8bd5029a02f45d58c60806300b401d8a2514620a14140827517220a2403485131452143c2808c97146a1aec28a8003061e107c4a4887918f2382447c88a911de276424a8a2d01e2264c049832b15f61cb44c5834509260bd41f28883000e0d52016ca3505120a145188069005a00c44228df3007628941878b91083e0a0413a827d0c662524376887901d6252405e807b0dda18cc187840102aa080451487e505262f5449d8a2716f61e6c0b681131292145459486bb0efe00e405488990aa6017c62684730cb1044e4928553078a0d843138a2c81d70f9c038892f1272382464b89d916621ef459b8c37148102f64228c4d08e61bf203dc6ed1a5900b60348df3007628941878a311722107c142828104ea09f41448633005a0ad44a486ed0fd206940aa820114520a4c5ea83590ab6289c5bd818b0f3605b4530856900f6145433284430efe0d1405486ff113101ee376830f017a01ec08f887b07e500b6518802d102e12844c48a2c805b01a401d8a2514622e4414282890c661bb44a48879005a38242898c9716522764514893b0f7a044c47c8afb189a262c4d389a5125e2902016c30f1722107c144828500d228c44a480eb00b601a46f9830f088a2e4420f8071007600b2100c201188630e451345e79be61bb45188949061e2e4420f88fb1bee2ca405e411f82da1b3439540eb8dda26ac6fa85e6805b2bfc016811f03be015e02a805701d52d7602d83f296a32d442274b018dd22c02211c4231461239e44f836116b906260f381590311239647288e7154e363a5ecc91d0c4a195c31e8bd89bbf014c254833a8b9f171c2e78a308f170bcc6ac412d89d61e2a095c12d013a04aa6b0c6ed11612ebe5d784d8829f053c0bb83c499bb31d46444cc7829e377a638c43b14b9317630c8bd28d4b09ec15382b90eda1a92627c08d046631c24eac7e513a9223e041888e977b144c51946bb8a2a046a291ca3f0a46350451945d1944a1aec2e84a0385760b1c51f473f8b022f4a149c2070eca0a4a155c53f10c907f60fe873f144d04fe21d8553055604fc6324449861a1122099ca2d1062289c51689990265261e6638cdc92df016c5a8494f92d625bc52046c993321b222afc5db18b904ce5128a2d123a165c4a78a031779024e513855f01263802034cb91126e37cc5198b91083e28c41878133172224bc49c8a331be60c3c4ac803b144a107c518828104ea3854497893912b2107c3198515192e153c51a89d913ba2ca447c88a7115226ec2a287bd1482261c5e58069189e056c6b08e13145938560388bcb0dda261c70a8a34826728a42898071179628d40994e1592b200ec5128a310c661d9443c8d730f7a374e2d88a411ba5384e5368038979710c45ee885b005a12f243ac875146129864d48bca8303278c0c046b982b6298435c4e0788220f245344e058fba1eda701c6650741046e1b0811a9213247c51689090cae22a46f340458e9601126dec3591b791be665285550df12e4651a8a33007628947028633146237cc7038a330076384c70186ed144a256418784131a5a28b44108b909c2728cc01d8e070c662fbc701ca251c0524a63e589289b631aec6d84e118eca153a6bdc6fb011a0e7208ec09f1af5046608c811d1551383e02d8756983f28c44f18c1e9c1b106c51f4e0b93262c02703c633146600ec5128e031c0d02f645189ad102e))) (q (q (ReplayFast.packedGroup 6 0x14a230ac03f1a010d1e51282dd8f822bdc3188289146a1d6421988a9114e1512144ca3513ae0b741a38b1d1466289c144803b18a50d1e5168a311c3628cc1878af71462264c51487e7146a1d646d8863112922edc62a88a9114e2b9c2b7849502da22dc26f8d6318122b7216ec853145218845124289945a214c5188a2905121efc51a87590c6e2752144c2dd15ee2c7451a87591462289c5148a3313ca0a2429685370c2a21144198d4f0a2a2b9c0b681670e52311c45482ef0ea20d1a623ca35106620b46c0472986b60d7c0d0461594522bdc3f38a33061e18c45188a3513ca1d644a48bb71326315445488a715ce15bc24a816d0c2a1ca426f8d630b122b7216ecb1d15ee18c45198a31146a27943ac853f061e311c41989931a9e145416e89ff0bb215bc4938adc988f2bdc58e853f146a28943e0875917b228a2095c41d00a604aa5ecc7e517b11bde37b86f51ac52f560058bd4976326ec3fb4687923e10142bf44b99762380425c868696a30fcc1838b50868f0c3c21988710a2a2abc6228346808b0114666474b9cae396452d846105f9129e28884a68e931d243a58c46963b1bb458e4617925e244448342dd944a185c16e8d78919f37444674af79c4228d21a3c30f095a04fc1a38552919f233c57b8ddc9603374447685fa95ef2bdc6da8b0081bf2ec47008a408147037c051497185c2309c4b84e23813e0f3c5bf4e219462387e4a484ae9c330d844354c9599861f3470c8c948fc31d643f04c05925e301270eccd10e56333a16dc2d105b630ca170c2df05c230ca70dca35176e229c4548e1a8e5328d45db8949114e22a424a8a2d0e52382a70dc7230b4e3602665ca350eb2208a623cc4703e5326e6df85fb19950ace48d82b292e3326c40246879cae39645d88b1b12e21a1a26fc79109bd04f609e8a249c33373417e42ef8c62367a174c2ef05d12b7656e89829af700e448246138c261e8a3adc75b1b8d31d663a8d7a9af30b7c6bc48c38eb228d238dccbb118628a2329c6530e3537ce6f982969c2f0cb4331471b8e360fd270acd0d0e7923966bb88e4918732544614dd5992a184a626ccad1899369620b8c4a91cb23946ea486d883e16bc4368da49c27107c3034d4f946a1c9c43888a9124d341e673802d19c92ece48f84051219209628a870a8ddf2094377497f902e12844bf489d980e31b45f38a2517a2136c3bd889c94e728a465d85551a0d1cf6584873c9187330c3d1c555191d1cde4618bb280531b6401481ad0ad900be513899f0e6e29cc6a783f4805306b4515819f144e00bc01483f91c2628d42db88a70f45384e0d686d911611e8e3d187c5144a234469a8a2d123e10145c44b1d945618c458e425385921f9412943c78aa60d641e3435389420d4a1f6c845083e0fb4481497f8dda25fa5bdcb7b194a2922702c619174136c64f28a349af336c4512464f945a0d9432740a3814620523eacd790fa90ba61748854990f0d7c6434d3b908a0cb44834a8781f234ea4bbc805190a2bcc46f486792ee28d2407ca2b0ac62a1c43346ef9002203a36cc6d90dde289a44ecc95190231fc5f3889d1685380672b89711cb130ce6198a2c9bef2f6c6da86c08dd7185c3f486eb139a289a6fac4eb03be316a648c30f0a2610746484deb9072340c642423184be08c2603cc6d180d01160228c849bab33d439e8db5954e362a6d7c631177d369e0cd829f052d0216052835f010936961818aa49b2306b40234b578c322d5a293c91d0a4d318e6748cbc951711fc5f946e78dce318a361ca25080a183a2ccc599145913ae2758c890d862a2c0964d8f8c26363664784d91967155465945db88f22eac40f8c5917ce2f4415685da9afb2f9c26d877a9af7322453384289ae3104c00e83031b7934b64978911121d22f618188bc9177063445d430b885e0c2c5714d138c822c5267fc02d052d0d4e187841d0d890d3e1a783530c990d3e6c6834e8d8b216c36283e68ec71f4c3b14cdb825a3212659ccb9190932c65168597123a206a657ca2b0c621722635ca2919761554626ccc319b130e63768864885310a464486c31516340a603cbab18ea1b0c0ef8c5b1a052d0e3e68c9515d1062e3ba818a95632ac4516413f827e28920cecbab03391cf66d3873c9603369c63546c19b4e1b0257bcda518d5239657b8d908fb71f6c47244ed99b613b226cccdb09b113362668cb095431334659400b899a002a067c0cf19611f66067800a83df07bc3ec480583de20123e6c1ef195d13ae27587cc903f13ac40f442988521f32484c405121122ce0c68dea8c6f18dc51a46db8db622ca437c86f1469100e20185468c53255c58045d98c5217624f7c27b1af927ae60389ea8f771b4c3ef87bb0f6d21ee5508a2a8c4f1bb43134443913e110a3e5c32d0f951f0e43d8a2a8933227c24c45db8bb628aa35cc6ab0d7102f600f80bc81d718ac075411d913e0472393cdaf146914664f18d7a88430b3c21042b393de1f0a127c2b3168508ae13d872681bb0d7c06e421d8a3228b210ac22b048a087410a824e976f36d451a47b58f6a28aa578cbb71449226e5788a34905716bc16481270ce514ae44d852a824b0b2405481250cf1197e32f8a248d4b254c35245ab905616aa61bc6851775301648885b497fb00e46394bfb906230525fbc831123a00e4148418b91aa) (ReplayFast.packedGroup 6 0x28a22bacc6d0ae9173671f85a285bf2f4451282df1909170649b88271b810ece72f83b28b572be451c45a39c92246472684259cc218042128d510ba50b7e51e880512ee0b7c34b45758ece3484666456f994a1d1458d8c850aaf291c66645519c7e17a229ac1ab16760ad404245299352252441d845d932a168a222c44508ba184c57481ee88b72894513845b145a165c4cf8827123a15f435885750c3e193a070c937104e26a4070894d1b6d145e2488cf289cb19f429a448b8b56305222fca2b053e139222ec7a30889063e6bb8dd11602233c2fd8dd909ea2f340c744459972330c5148c8f1a46363a193c81f1be906e651a88a70b99063e66b8bb5084d04960928a2b037201f40c78a3310a605ac2898af704060c9a213ce5f1c7a39341d942d987ce321c16c41b9945206e4174cc29146106e651681b9079e28d451487531462208c519894913ca315470c830f077e0494515818f08820ba4217832685d304940c781b9146228ac5198a35129228a43a9882310ce279462a8e19079e22441878d99088220c44c988a7158e2b2c1df89f5081212b42b784450c4e059c332872d0b8e1704654831705d22ad44b6891112361f4c3374327886219920dcca2d146a28c44a48a290ea6219c0928a2b031e28cc41189e518aa38644538d99061e264c22b842707963794557841f037210bc23f84310cca1a3c03688b48373007451984ad146a0494515856f088a05f40bc8167064e2a6455a8665121206e2213c457024a28ac5198a31146a2524514875310ce279462a84271062264c45388a9061e0fcc20387ed08aa1b2c4c586d50e4a129c26f846d0c4e15ba22bca31088328d467c4427946a28a43a98a31129227945198c551b320c3c25681251456063c151818d0036079c0b084a50ad624ac43f8a2d1b0a11b467b43279462279421186ab0b8e151c582832687b32bac64343b38ea20eca1d5cd931c7a39347308601084a174c34c8e5b0eea0f6467043838e7e13aa18ac0e117f9089e39f812c83531cfc40f418f83522564113818f024a28ac5188227146a289c4498a1d14520b0c4f281a912b221ac4ca86b50f9a2b4c18a4227945a20c451a8a3113ca289c35a89df100228cc113816b024a28ac16181a912b2265443f84ad15a60c5458588670a9e145c1b0830f1c4615ac02681e5088214a403384830b850c564ac82070ebe0a2c23f88dc844f28b44188a33146a28c44f281a912b228a43a9830f0e5e27ec4fa8515144e1ad44ef88f70706171c4ca887f095a04945158ad3044e289c51881a912b204945158a3513ca1ad44ef88f707061f2c18a422791520c542c2847f086210bc70582a109661a3c1d58577038a1964164842708ae117456c8226884f111c0b6855709be2ad43878c050aa10c5651a88411aca1b9451a89e51aca1b746b141a9862a28d451889e5144e1ad44ef871d070622a42c28a33132a25241c8887f024a28ac3a98c5503520b24161830f095a122c350844f02da1f8c4ba84df07e90c564298a28835304945158a2714621ad451a89e5132a252443f839113be1c741c188a90b0a1d4c1508a3318aa0c5444f83610b8e06a418784ad09161a8422784a502ce358c213845f07f22a6434783e7156a158c041806d14be2cd44844227811a089c5a3471d946a28c44f28a270d6a25244ca88670ebe1d745f086d70b461c74516870d0b1e2ae2420c75f11b91e2618c8bf6801327e4004465994560a7614e87888353049451581a9034e289c51a8a310d6a27944a489951aca19644208c3510a6358c3508a28916f2ad45df48b38f160fca259c4b3116504ae165812a91670b3467e480388762b641d1429581960a523f7c68f068d1de63bc84ea8fc72f841bb47d985e60fca3e9c7e30fde29023e6ca311296200a329cab5107d161e4b88ccc86ef2ad42c34315944e1f4c1bb83150ca50f7e5e9880487b70f6c1ef8a3e824b049451847a792ba34e41f9477994ce33720cec42914ce0672394ce3d0e51141e6f685068eeb232472e45e98bd239423a8cb8d122d1ca65c68e508d931f6446c463d8fb22352005c00b11a918e63ba88d48c033a2430045d39d12174a31bcb511465189e56e8a308ad714542b54621801e32da2fbcbb11455129e4598a2685a70b4c25344df89be28a22adc61f140d14a636b8a1e869f18f41a74023804635c2219cb1d14550d1e1988d90861722ec5154203861628ca042c20301090b763138a2a83df0b740f742af89260aba075c75f01d508ae31c822a85bb13ac3e642898d92289a03fc07f07cd06760ce8c8884f317dc47841bb800e1a32092c125199506e6041817e834306ec0dc8104824b28d44eb8a2d15ee0a245198b1d144e0d1c01d842f086209e416e8347163a2bdc1448a33146a1d644ac803b085e10c451381a10c42069c51889e518aa10cc1b087e71c360c3c09286310a52153c2ad87a7061e27d44fd88a711520d84151829700da2cd41dd841d159a19bc3bc88b70056379c4c783a88ab72bdc1448a350eb210cc45388a90c6212542ad4279945201f40d041258106289c151803b0c62128c0d38279059a0af445089db024a2b1c6118147079a257c2a9868d1ad9188657b847f051114a61448af7146628d451882dd0eb210cc45388a9163a289c1a382a3085e10c447f84050dce27ac01c804307f2)) (q (ReplayFast.packedGroup 6 0x44c1938cad19ce31b42ab844514660c3c71c81371972144c12385bb1551063e418847f0b1904de7248df91ba217ec6b78bd1103e32940678327149233a46df88e514422f3466b8a33146a28b451285811b0632f439684ff0fb635dc6fb8b010a42136c6368a310dba371c24b818f1c7a395c72c874514b6168c4b984611706347c18c85e508ea2fdc3688c5a822b186451a8893162614ac5cd4113944a039c5168831123a0a441b085bb15ee12a4515819b146604dc519830f144a039c51a8a2d1062247430c86570b7616040898a3115ee28ac0cd829f043a11c4244831908aa075c5fb85a9022908765198a2d144a24740738a350c32195c2dd85811062044c5158af703360a7c51886ad03aa078418c8455097a2fdc2d48473022904de514873f058605ac2898dfd0781045635f86d113de071a074cd091c72109a073cce71ade2f4440f80eb194a1cb427f80cf15ee28ac29f87c10ffe33a43ed8a25053e066c53884db17ce16641fd83f101ce03a430d8a75146228d451689930a3e045463683150aae360c2228cbd0cb22c045128a2d146a28c44c983151b0635bc6bb8d8b18da147c6e8883117ce0b2448e8ca51466392426084a1061e16b45148cb91c720d145568c290c9e08746df88cf1b8e17ec27e8dd9087a335c14c83b31c9a38f428388c1026e28b40c686d7097619aa09bcc5b026e0eb43098b148533395c72c8a5b12e60b0208aca2d15ee28d4512851f1462264c418859907f60fdc1f883eb061628a46148a33055e12a4515829f033629d416682bd0b32186c164830f0532087c1e4835119e617fc1a2842b0b5e24dc08a435187920d441f083a48cb70c3c02d4637932628d44a48cf1105e1b9214cca2b0a7e0cb40cd859917de2bec2488493053e29d4187841305320b343b3850119dd1306519830f082610d428984c1167a090c1014599945614fc22f41338266289a15accf511ca309c17087410e3503ae5128a2d146a147c5188a35129203ac21182b48ab728cc289830f0c321634419802b007230d42ad8d9f11c516365198513061e3114250891d05222d5c6af811d083e2cd431b80a509ca016a211ca2b145a28c467b853f144a1d8c0cd85b9106228cc51a8a2d144a2d5c48e8a311abe044c67b89e50a262cd405284a1061e107c2728aff00b60f040b18c45088e21e423584610186036c1fc802508062212075ca351462252451a8a2b056a28c45148a330ea62794435872f13ea27ec075404f945a247440d85eb0b3216342e38039153210041f3885b009d0f4620e8a3309420c3c1a9885b085e016c1c8cc450c6d03ae5168a3119ee14fc45489e514521d4c62a8a251c32247430c87ed061e03ac4ce899b0d02197c2c688490072185c48386bf0f1a279c59a40eb945a289430c89ff123a28c44f283d101d600ac4c186ab08460e4442383f50cbe25ac34087d70cb50f4651487ed0c3228c44f2875318aa28b470c891d120e107c59a83d1015220743f842b5944a28ac44e861905691396289833110b605a443c42b5944a28b45188763146a24744f28831132e264c4a48cf713da0c6418a86a31466144c18784a108260cb4707819b146628d451889e5145a289420b816302a61fc410182b509c91a8e3038657022630145fb8c350d46164c22a86ab0a9e1f3c4c783dd0a8d0c564d4862906292276518886f945228945168a3512920c64426ca350ea627943a78d62908320c42da87919abe2b1a359ca350a9e386455746118b7625ba2efca3113ca264c18c86b30d4512b6519830f095a111a272ca8909ca28922c9ca2d1462264c426859315620fd465a86ab07210f4651487530bbe19f42f687910d0618441e88aae89cb177c27247f1946228b44c183f5100e37ea21ecdd10bf610f23e0cbd1195a1d4449e832681d7289448e80eb0cfa00ac32f86ab1092211c58b45d98eb228943e0891d0cae17642a241338dae04ca3b1c763144d1f8e33587d193220b023e6c5fb19151e8e0e8816e8f3b2e444da47758e5629323b3c68d1c2d1d4651284db17ce2f44656819d11391cce49a89f68e172cb439946b180321c2a2bec57d144d174651387491459024e36a80928afb1744358857c8e9325245f8470b945200844c28a7f0e150a6614c8a2a8e7f28a416181ff02bd1bd63b686f50f5d1ce64548c7287c3171c2f5418d945a20c44cc8cb0818b0a7c0c681c88117022c13783e1018907be6528c5909d632b451381ef042e1ce239ec05114851ce66478b2d194a363c6478733948e1d22398c6ed0ad91b2e3b287f0875b2f9c6c187670d9507c66528429195a085c0f78d8f191e07c41d6449986061262396c0cf0c791c762d78732811f023c1f9470f85621f140e346e58dfa20d4437462384f609643118812851f1b4c36c828e8d9732945e88a25162a1b2c1708417168a342a36ecd771b06362c10e46cb994a2c5461384371896202436542898dae1f4439c82888d2f33d439e8c27086e2024647461f98da187a327cbd10c9e289210ecca517a2289464f821d05c201ec34b8af31b491b2e57984ce8ccb227c49a82010f3a1dbc601455797a235f451244bb94f212ec398413798b6289c65c8a29026e155a32ccb071bed193e5f384db00f513b666c8cb309d9187e5138c591072336a2bac62513e1155e2ab85748c2728f461945e991ee) (ReplayFast.packedGroup 6 0x107448e830f09420d4c52b899306b62a6464986ed09f620c44a482f50f7a0f444c58e09134e04da08ac0e114620942070ca2d146233e40118a2b0416053410e81ff01c228a408a8a2481c328b45188cf9004628ac104820b03fe2a3c0a6821d040e03845198a2d19f2216c1ac8a2b0a7e251c20e830f09420d4c649805b085e2e7418088a5072a0e1c1cb83f30a2a0f0c54380a90f0609c411680b70ae503865168a3119f208742ea8023145607fc51480e114490876512814d1462008c103820103fe0824105885b0c3228b448e8207132620c46f783151abe08742508a32843b182451487ed068a016c19d85af155a069420b86bd0aa60f0c14283c483af374464d414d945a20c40118a31029a28945168a35040e227c0998625123a235c48741a58fc628b20a9c6bf0c0505365188023040e28ac0ff8a35145227f444f80e4826728d40eb887681cb28d44a4887681472d9c67082db165a1e5a011ca3500463882049ca3119f1013e1c5838918ad008e5188a250046189451a8a2d014617645128a3501ca0b740118a25145a028c0728bdf14660c3c2508625146a024c20e8765043a1f944e189cd123a195c3b8804f144a008c51a8a2d01460a9c12c8bfa809f26ec0a68361192604cc027840112a61a84362885b0d7210bc178805b0cce0fca0a6ca33061e128420e891d0996188c4088813124e016c36384010d7e259c4f48bdd190e27bc5c28390809f0d841878a2d123a00ac1f789c50b5e3534552885b02a6055c19f8a3915f2013a099c3610c4a1d943f289c3139a28b448e88270bc6122c43086bf009e27bc2d540e59452024c09980e5014628d40118a25145a247444f85bf11ae075c62840e5944a008c3128a2d146a024c514891d0146195c62488e71465028e01181a517be024c051832d144a28d43b2821d0c4a1f944e68a3309420c3c0728023146a0942072cd4d0d8e2f7416e82af082a039429f814d1b4e123c16781210a2d024e5128a2d146a008c0758625123a15a4049876504aa195c13e89270a8a26ec3de8a3510623014705898f134e374a13eca35145a15a413e4255946a28b451280230ad2024c10e87650c4a1fa44e1832d04a20954493841306b21bac48e8a3309420c3c2d6805b068a2ab414c82b9105a229c400888713d2318420b8159051d0a665128023012628d45168569082618943f48a33061e0cb42d68aad04a212841a28255123a0fbc3528993167220c43e8428f967228e212ac413065a28d43f48625134628cc2d68acf0c8635ca128c69b1459091e28984a1061e016c1e04093945a28940118be7043a189451a891d1ade2f4440f8a291976091c04981a5944a008c51a81a504a1024e2ec86570b0232940498d830aaa033c396875118b6261c6618c6b16960b7c3c787db197a0e9c32c8a2d146a008c51286250bb215541d38d6f160235dc2c08d83197a1fa410e8569123a195c2db89c30d5e28d42c08d831b1615a448e86250cae16dc6fc8dd11466128418781451c72312c27a8c9f119e2f3412a8a3504fb0a9c5fb425585360d5c0168497010a03a427285bb00b63382128ca29144a28b4011821d048e094451a82b90b8228cc5318311114e0adc443841f1b76128402d85130eae296435782b10e6109465128a2d0046087451482470fd215a43128a350b6e1bac4e18255144a28b4011821d1452091c51a86250fd215a42db89c31b761ce41288a3284ab0a6c357853f1b7600b414b80851466130428980470ead094620984a1061e016c3578dbc848f147c51a421d944a28b451a8023144e0874049418f91a60b442b740eb93ba267449440e99c9203a2073c251078d008e51a8a2d1462039c513874901ce289c51580230a7e28d45188a2d144a1b540758c7b0046063c51541458a26027c1e78c6f028a2c320c7ca2d144a16e429f818f1469008e0738a31146a17440738a27145a1b545128a31146a008c12380eb94521b445fb4023804610740738a27145a1b5451286191462087448e8a2b146a039419680eb048f008c63d8133992228ca075ca290da21fb451983ef09420c3c2d685f3134603ac5128619126e194422d40eb9622295c0938db3051e03aa011ca3101ce289c5168a350e92039c5138a2d0daa2894518821d146a04cc0118a32826728a43688a3307de268c5fb831f0fda289430c8a2d123a289c4cf8597065a104c2d68acf0cde190c47e83850af9008e0998c7b08260c3c250832d144a28d451880e7144e14a402d85ad0a261864516891d133e165c0118b0306b20f0432680a9082e058c12a867919c636aa099c30f146a28b451285810c3231ec07388310266163408982b1090a182a10eca2d133e200439a41d7961e21c209bc9d9110503ae5168a27133e28942cb836506ea201c01740e7946a28b451280eb01ce3812075c0eb146604dc57b80eb01ce28945158a35145a1dc408a41379452324208aca331922247430c86570fda160420e88310632181c5fb8d5f0b5219a420086bf192609f41e840eb944a28d40738a2d0b0203ac57b8a29031e28cc1878a35145a117c089ca330a26160441885bb166e1632075c1d7144a28b40758a3101ce04545e88be709b632940898327195a339c6368557088a28d42c08af71c7204dc0c78cb883af03ac57b86ad144a28b451880e7022a2f445f384db194a))))) (q (q (q (ReplayFast.packedGroup 6 0x181228bce1d148e306c2a485950e76169219acca519b21c2c276433386662e720aac359080a023429f80d905421dc420a89b712660cd419984310356082454d8155052e320c164812f14aa15d45134507945a264c4a088ad179d13c64a486f6899713ac5068bf9194a132c09644e58d9218f43ca8ca5019d137e61c8a2a828701040a144db8d261a5465f894f12d229ba265c12518d9130657a820089770b243f2880e89732b4452a426580460ab45198159150e08b405d826515bd125e2a3808d18f9123e70a8aa719e90a665848298854731b4151443388b610ca12cc2590cb9118e6b7830088b7338c51a8083145a1f2c6dc4457929220621d6c03f17b90ca6348854a85cb358c3748a1485c725544ab897d116d0b860b18cc081bb037422d42d9904e0f1a151ca2718b237aa0fac2a31a820c6c15d825b03ea0b8a168cb1b0bda0ca433c893909710ad67248a4e856718d45d04083946a020c5168ba10c5618bc44f8a311bc2249c61a889b11b62daa149c9350ca5092e49888271226222c48641c18636118a0c1c24b04922dfa08cc93700722ffc51d856481e720fc6cf866d011305f45ae4083945a115c0418a35145a20c451889931292279416c82a303360b4404489a9126e046440c862918d21bc455c8a63037220045ff815b10ba357442a847103810226516808300fa28cc51a8281011228c44f28949106228cc28986ed0c621f84159875903061c9c705898f0c2e38644d38a41076e151c65486ab0b8e00e454c83f901e621e2044cce709420c3c2898d830526035443c8bdd02c605a421e8089190e1842149cd83145a020c16c8a3309420c3c03e82811062144c673829308fe31144658089123a16ec6af824681e705a41f34089810638e47248df9024a31b45198c9117ce28b41688c5b1a060b6407982db180e083c6748a3510620f1c6df8d6f197a0ad409b8bcd19ae17ec6e88bd50f1e1f6c69384f5146232ec5e98089075a312c5d78a65187e37645da80e90b9a1d143a58d1303ad0b46519807d146a28c44f289491326128418785130dae352c16884010aba1d740b68e19088e080c43c8e230fde2c1216cca33146a28c44f2894913261284187851300fa289c36b86d51a962eb42e38801186a38647118a991ac6153c20086030d1e0f9c0b683470ad503ce0798af68113144c08e8ad10a2601f404f8089079e2bac16c40f3810628cc51a80f300fa3244518894913ca38643f68a310e9e28cc2898d9903722134170877d15920fe4172887904922cd2079c7531469020e518808314521d343768a2d10620acc51a8d99037225244a2898f0f7230142d84083945a28a43f68a331462264c3a78a3519f21d4c4a489e51c3231540dc8d6305c22ad422a8ac907f21b5418c859f008603cc513819b054611fc236842f08622f74599888d0d1e341404181b300da247c59a85b481e710f4079862689171b5441881190ac103ce26f80f30d0511d63688a0f105111866368d0300f62aac4bb43ad875a28f45fc445b9676182a222c30f1c0d10f651984a10fd5108e250830f14ad0c9e2118326884b37442fd87068483090411f8ae28847149c5e943fb98da289c62c8839044e32121fbc42914190fae31a851c877f0f3c1df43e196f6318a1e8c08d18e213dc40140f38a2a03ca1e3c89318750eb65f3842919290b4651a89e50d6a1b544cf803905a22ae21cbc82702321b541f74391853e066c67f86ac8717055c5f6438994560a7c0cd8a70870f2cec2fe4385813e0ef2170ca3504b21d7c6b142d18ebe219a022cc2705c20c5402242a7854e246421242c192320a9c16884f10ba60b046504375991e24ec18f43658b0a30921abc41f11c5002e266800a86a32a8400542db85b62a8218fcdd51b190c56613843710110c2e65d8a290aaa1b22180c7d50eb5095636c81a705bd054e3b0815283df329412a81ee85bf1b2c5154195802e065431042dd903e1de419342db980e2eac63a42d19cc21802160ce610d310a9e71f8e4c85372f6c47642998d8223b2147c2b105421eba144cdcb14490a1616481e10e39095612a844485071994515428189ca28ca062c0c5144d09fe3988a2a84fb1bd451542718512289a004c93f001109560a68b4284a3343c1e3424d994a2bcc596855e82a7054c1f7421d98fe32043fd8712834b28d44ec89f310e506764c689a5169d059e66a8ad6829b067419341158ed6249a089c24d03850386218816704122032011ca351462008c70f40b5866202d442d402398f628cc51a8115034a28b4512858101c228c40118207029a044c21181b90439044e0a6830f146a04545168a250b0228c40708023040e06e410e8023146a0384512811511c22a4c0d28619145a28c43b1819b13ca247410388671152177c2c981131a2d08764ac89530ab50696512861901c21764516414d81c2227209bcdd10bf6288208aca3114660454187841306b212845128a2d123a28d407089e5065a008c1038993106225240dc8c5510d60eec454890111f602a44378c691922091c1a285cb082e19f40d240b5816a21e208ac0e10046081c41140e181c228d2075c5150265038651980e1144a05345168a3119f2087464882dd1451038608a80e1029a28b45188cf9043a008c1038a2503fe0a041048283151e09fc1058a291bc628cc67c885b01d6) (q (ReplayFast.packedGroup 6 0x28cc6188be71756008c22d8ca5019e18f46738d6f09fe069c51884a1145a264c4188dbf1c7202342fd82a1117e32e428a80dd1bf20c3c6c18dd11c9212f42e18aff082216ec5e98187000610bc10187f50f922fd421e816d0b8e28dc0a68a49141a33a406f8a2d10622cfc518858518820ddc55a83ef1bce20fc2c7891f137221545c9831b1095037e37f8cbd144e316c6938697049e07c440284f5026e02d4666813f179a118c003879319ae109431a8a4f180a29b406f83b2830f28cc25e8411061e170c6188be71756008c22d8ca5019e18f46738d6f09fe069c51884a1145a264c4188dbf1c7202342fd82a1117e32e406e854b1b063744724868f17e60a7452186bb068e31642148a4919d21bfc69384f5027e086c10c84f9081a0a945a3846d0b8e0d0417b8bf5087a304c17c888908ca070207cc023054228cc5fa80f904162f7209fcca5085228345d580cf149233a465e8697026e2f3466b80b50e2a323c1d98a65149e10941808587187d037625981e317d502d653b834b0eed020e20f834315fe014402d8c8718c101ce1878be7083a35340918aa880e3032c06e406d946228cc4fe830f15ea145470f83310656020c09f8071016a01cc521806d16c20eec3188c5f00720fb2038caf500e2080209fcc0f00462bd422d81b910ce1b9c5b088a907dd01c670f851500e2120c573407180460a8451980830076303c14588eb011a01c43f28e1f145a0cac198884515ea05b409f816d00460a8451989fd0076303c145808d0fca0304250830f15ea145420e8c910ee210845548b3b17ba0d4c0548bf5087a02cc2c180ef045e08dc1348e190d6613e46538ac10876297c0c981870e1e1d945ec413f876a18c447b88a7115226ec09f841f1a762d5c207892d14aa37fc4f58c2508021ae442d823f1142276c05485a113c2160a09fc28b181e23dc453863115ea22a42a289bb145a185c4fe8e1902da008c1508a33007602343f2830f0a2a2aa435980a904920f2c2c1837d144604fc0ad80b7109e154c36a85690b4e289c6118678827f05b40468a2d045e08dc65380bb0f3e1cac52f891d0caa0c72041c5151c3e008c515828b010604fc1958331145a303c4758845076a303c70f88f70912008c5158a2d05b210040d580390daa11cc4c4849e876b290c150808d0df626e40778b5505222b44059891d190e1a3c6a442d9865628ac1988a43091a2fca09fc32b14560cc4521802310f22b9c009847d09022fca038c5151c3e0ed409f82d900e2387c28a8a33061e120c5c342d9865628cc18785470a96216c01184891aad04fe241843c80e305b4145851513fa28cc1878c0f11d6387c2a5885b0c62008c04682d906560cc452180f90a8e095464383bf145a211421f813f0a2a28cc1878c0f1c3e152c42d8a2d00e223dc45383fd15ea26cc62086d5007104fe5138557027e2d5c6c38ac7094e0f241e6846f030e284414b413f8046289c2ab808d06560cc452180f914660c3c2a3854b190e12841f4891f1a76107c6c38ac717d6129c0c3813e81f3008c0928a3302c212b406180f9046d0ed60388af5145613c416f42d985b2008a038c28b0046049404689fd1c3e0cc428a8a33061e152c643885b145a211437d89b902320f2c0388a2d06560cc41f682ef076a18d42f38a2a80e30a4448e82d9011a2aa4038806d16aa2b4452f42d985620a8465742b988b60802145c4c11462303c01187cb095d0a1e15882ad0af2289a12cc91d0215071e51587e509bd06de2148c4c82ab1e641d34119937228cc61083e3155d038602081eb018901d60db86fb00460a845198a3f1a82061c0e38075145903065188c8d0182289c2948a30818328c408c835900461014046883b01822bd40708043125601042838553074a0e842e38c1111e629ea070ca33004627f4260819b05b2038408c851515ea055449b86c3011a0a842028bbb0d0a258c30c8b52823328b401182d901c220ec260819b0b02096415c82870006229c08c8ad1112d096641d8937167e264c4a48c68832b2ea45d9810681c30384260802301b21a3c001883b15c224dc59f89c1146228b422440e185b213040cd802314662bd421880e1032a05b451889a9041210044a48dc91256113401d828b1ac60b2412c444d90761bcc4c54259850e096216cc4c1145a008c57a80c1089a0b621ecc45b0412371216cc53f08e2066c22d848b05b2100410489431b8a28c402186fb1292127c6b142d98a7e20ec49b8b3f05b216044d4808d05420f64453845508ae28c203fca4300fd0fa652a855d07e50f6660883e907b23522226c02310762b8445388a9138228c4224c99318d1030651885290181066623684690ae5030601184c108b605640cd82a10a2a03045f680b9804605640cd82a11466066463380b908da11a40e484a5007e15ba0ccc023041605640cd82a1146606640cd8023054211b42348a45089a185452141998332071c5ee8a4301b611222b7c30d1485030606080bb01f211b4234844c875b289c0118a33094a0eb468081c90172111a037c9fd14661454554806f155d031e063822c8acb18c42bf455f94be1576519830702fe113a2adc6871459155e296824e8a9728cc251843116e9151e51984a30046034406a868f17ba2dd2295c91b122216c2293c1ff0ced147e5f38ca5063e323c3bd851d9c3a) (ReplayFast.packedGroup 6 0x12142178a3100ea290c16f4031856200c427d8a2480eb0fe401c84d7142901ce05d80b7045901be60786ed19c62604548406d82c228ca02cc125004501561568379051d013e05f80c680630a8414340258982001e516804f181e2bd4003802308b600944b3808d00620a840368a3313fa0304187851505de2aa4037801b003e02bc5aa820b03fe02ac0568a3100b233dc02a84bc80df28c41458007004a18c441f80c105de303c57a886b0062008c150806d14660c3c28a8cf70942016c1a2855318c201bc6438879041202cc077404f981e00c40368a3313fa03041878515083a1dc405c8aa9146202745168cf709422f740c38a56804b28c46718a33004627f4607828b000e229c45489bb145a037c01280750fca2bd4262863106c2023401d82a113f627d428a89070c2e2d5c496810b1bfe27ac0a986a10d4a289c0ad89cd009e0e0434883a914460b9a027ca330942008c150830f009e154c1d6820b0ee22dcc450404f861e224456585ca804b28b400387e5114e22a44dd8af5098a14544fe8a3301820c3c1b08b3500da107c60788f912fe0cec09186310b5e00941c0807300ea2b1c2a984a5082e0d14477892f0046116c046803100760a8406f8bdd041628c40278a230ab20a243458d4481bf03c4518407580da303c51980c1017228b400388a7115226ec6078a3300ea205c250882080eb001c31887e50046023451989fd00760a8403680c1061e145402d80750516001c519802300760a842dd809280eb2a7424e8033006a009403a810e8173012c5188d4d095d02be011845b054228cc54381610959024e0308065021101d61458631123a195c039c63100462bd4322864913461512018ca31004602341fc8a33000e00ec14582a100da303c060830f13f627d457a8515145a20c44bf87e70c6230140188a2d0c62301441886e1098a263c0764031944e024c0cd803f0dda35cc4c7805715d60424568891f137200e42da884105ca135c33680af08da2fd2003c0071c41009656683570cf1001e1458a2d106204e45188023011a00c40038a3301821284150806d061e00943f6828b106228c451980c1094201b460789fd061e1454001842f04061fd41ad8bf5087a05b42e3896f0aa6107c20e811915962cfc6548455063616841768313142e0bac2e2402580e603540d686c70aee17f4305807513722b441488181123a042c08380ff004a12f41a0841b05ee0b5416b82fa80eb06b401180d507f228cc250828b054201b460789fd061e2bd428a8e19030a358c1728a2701721afc1b584d713de093c01f887d0aa60a1423681c901f21acc0fb88950836104447a40738182360c673802308b632940038c6d099a14544fe8a3300da01cc6038a4919d235bc65e828b145a20c409c8e391bf2062c37f8dd10bf628c46148dbf1a4e13d401884a1181e0c3c7248af5148604fc5fa8ae7087a154c1da80f91c321acc5e98183083632e45068697026e2f340c28a27049e037c03a418797ea32ac21e4185981e2bd436886d51ac504fe0118a33086212145f94139945a27f4060806d14661284187805b083e006c011801d146e10dc6e78e39051637e422d8ca519ce001c63684cd0a2a01cc603818b149233a437f8dd10bf628c46148dbf1a4e13d404682a11b06392441885bb17a61dec0f78e15026e2f3466b81390516008c36886d517fe00e425c413998b6150c2318425054e075c6b78b148063030428a89fd08fe10f45738bf50a5a14dc011845b194a001c63684cd146612841458ce7054201b46fc8c0f061e360c6e88e4915ea28c471c8c291b7e17ec0398c071492062c67486ff1a4e13d45168d6f197a00c46c1845b194a13345248ce9197a37e46df8dd10bf6062c37f8d2709ea0c3c2038019003a373c21b805b146e33d42088137179a16ec66b8bd30ef637546c68a65187e10941538a4f03ae0ecc58a8e59031e0e6c65c81f518b100c62a98075027200840ff811d006221aa09cccb9141a1a5c09b8bcd01be2f4c07cc91d10621e4430640df99ae246422d8b2d180e32945068c8f14ca2bcc6e8807b01be116c5798c6d0ef607bc04682a1060230fc1268d9719722e7c0c289aa81bf376421283ab149e2304051c0a3076501d66fc830f1b06312c67083f319ea114c0be8459026e273c1a28bcd19ae16ec1d98bd3149e1dec21281ef1945001e5188515018228cc187828b00da12842a580df08fe2fd4041802308b6023421e852d01ba0a846078af5145a20c4306899301f228b4518851513fa0304519830f051601b4250854b01be11fc5fa82e9010610f429680dd181e2bd41b089b9114e25bc20880750a8e18d43fa85b50b8e32a44b68d41000e14aa03aca2d10622cfc3068a310046116c046847f15ce05b421e8bf508e214b406e81a714661284150830f0abe247c4838de70c5e04e42e387f5027e0af413b81cd1a82125c2018074827f069c150880f1bae1aec26b8365144d04e65188a2d132632a4330831702b61aa402f831a81f321ac4b38903121a2ecc31a810b030229542e3817907e604ec09c8b4d1a8221d206fc28b146230a4011808d13fa28cc060806d0a2a0c3c2a581a709420a8460789fb13ea2bd4516883101be01340288c8701f2020c2a98acb0232346421782030fea10f40ed85c70aee32a431a896d180a34dc53687d281bf))) (q (q (ReplayFast.packedGroup 6 0x11b40cc846902da2a0c2ae8a290a2a07d43f685ed040e1e044f08bec824b249c3aa40a18046021c516808d1b9e37342a983a30b8e28c451a8c211072289c01087410142010c0a340a19466008c01b808715ee28b46e78dcd0aa602341d084f71072289c2ab819b146a116c14f8c8118fe07f40a78125080208240ab894301b22fb405087890341053e41c8a271466008c01b808715ee28b40468dcf1b9a154c1d185c7074213dc5188a351842155c22d829f0ff6320463f81fd024a1a3c1868c6f1452001c4a489931566078404e8c9d088601e45f64147946225244c984ef195104966e78dcd0aa61fec088807703c22262043ca31012a008c6e78dcd006e154c22d8a33146a05cc1b088a9114e051c5198037146a20e45138023080a247c516840b081a373c6e685530ff6320463f81fd1496021c0f98005024a058429b8ad904c20f440d88a29198e053c00380a9083e1e0c3b48de6828f061c1878146830f28d45168839144e102c2068dcf1b9a154c046829f0ff6320463f81fd15b20f4427b85010b8e148c116899310e905ce0118a2d10622b420b0c307146a066c205840d028e2b6413083d109ee06c45148cc705e60f6400380a90d1e242c3c141478a1e106c1e2408784de01e456c841b113100de011808d08b628cc41c8a27053e1fec6408c7f03fa292c1088087146a00dc202840d08160dfc51682b31462086c70f8233033612840a38023011a0a7c22d8233017a09bc5148ad9165614dc22f414783e612dc0028305024a051c34e821c828f066c10d8a33053e28a459584bb0be2158c22f858301fe14dc63b4037946228b41088087146a025441c8a270336086c011808d053e320463f87430e8e25240d28161129220e451380230aae066c10d808d08b628cc14f8c8118fe1d0c3a38dcf0d3a10d410e8419041e20c401b818708fe11dc1598147036a26c45f68cc50a2a15ec0b9891b047229842b141619452001c59588f7185626c43e189dd0ed61da40da82b30a8200ac0ca4147926a065201bc19b011a0a7c29f80d90f860d9c1b182970f5624cc01f803702c224d44154095946a387a043ca3514620844011845b1072289c14f8c8118fe07f410d80950d3a051c5188211000e04cc3b58769048a28c4108800702661da459580230436116c41c8a27053e02546e78935010e254411f408791ee313c37d823d010e02fc356891f163d051e0a380210462097c3d484f9036a06bc12481411c3d051e01182111462086c22d8839144e0a7c04a869d0ff6320463f81fd096e387c0cd814703662b645168537030d06ce5168c8118fe07f441c8a2700460844518821b012a116c14f869d096e387c0a38a33086a155c0cd81f3011a1fec0c3853707b60e8c17980230d1e023422d829f16c638142b18aeb03660f9c5f6823b07a905060468839144e0a7c6e6821d081605045dd8e051459087641c8a27053e320463f81fd043a280c29b8df30d5909260118a33027601dc5018530830f061c5d041478aae066c046829f0a7e03643e18bc712f218c41648a030e6624d42f781470b9502561088a311452025437d894911ed02565148a310422001c09987690ed62cac10d8839144e320463f82490046023441c8a27053e116c1198a3104222cac3fd8c8118fe07f404a826f145a0e8431b8405081e2b6429b802b07d6117a124c1f3096e17c41228839144e31fc14f802308b6023411781af149628a46e7823313c22dc464081fd1b9a155c2a9802308b608cc5148a330742297420582f30d1e158c25d84a101fe160c0b68d3e848b2484516423f9072289c0cd87c3052628b210dc20703fe084c099421993b228d2109c0251451084644f8a34841f28d40998b0b13ba15ea0fbc85907262af444089bd146907d608d8e02822b28d40468b6d1b5a05e41b08c871462060409983f9022a23da0f1c00703c507c63b2800710e107be150829483c716a443841e1882238320e6ca3510e621ac10381c18a2a009435841b9883a377a0dbc527145106ae51486bd0c3a1e02022cca50089064e49a85a10bf219ea0a0c40b17920504082418f848a084c1e8418b8d1a34420c4c4d9191e1474402400d801a005468c41878c6a18c4305418585421e7438441838742295404a8b2e82c30a8406c8c37020d054e41a8aec827f32d409cca0913d5011661f804508c5049613187751451048e11a83e68233375419a40ff81fa06c41088a3e81f328d40128c78816f02dc51a40df946a22a43b78876818f169c11540c19452155465d8ca51756033c10781b6817f18d4318880e817728a405d8a27086a28ca05dc529146902de0128e10815f224c61e40ab806228ac71082a1145a02ac05b80ab006228ac71087cb145a0fe404680250412082c521809d10b602bc16682bd09521b540f08a2717322d7c249849116d2379a057ce21006228ac1508577015d02de0e280af8daa11c45cc40ad817602dc5f640ab945a00c4515845b0542023401280ab040e0274036804f150e1fb436a8a2702b2062460b87870e3e37fa055c0311456116c1508e2107f203442548a3302c20c3c5ee8b6d0cce030c5f6409d840e3072039c5f90ce216cc1944031806201be21980228063303c3b287e50dda00c4037808d004501be37680250eca33ac0378b55150e01cc63c80231bde28cc0cc84a10896) (ReplayFast.packedGroup 6 0x36842a9809b0fb20e8a073c0a7082a28d45de88711466009418680e680d3224c01182ad065a368415680a7082a0334202812f0aa6026c1f987c905fe01a45f1411586da008c1568415019a28d45468405055e023457e812f177a045444f8b5b1465045610380a7082a28d4435887114662564012830d04a22f8c0b184a5079a0f2410a811e8223008c51a811114621bec06689e5011a278c156840506b230646ed81410a99044620a8023019a28d41968a290fca1d940128a31026603be45388a9120226ec1558aba81c30444342810681bb1fa44668ac2818b08dc34f81570aa636f41f38129074902ee15681910d4e2dda055c0d7007e0ab40468d2b0f41024651a894901f101e615086b6809f28a40038a31017601f40778a2901ba016444982a103fe2fb412e808d045e13e412d869d034e001c1b0804f14520a840ae8a2d146202ec062891f01561594293404f8aa6013c514815d145a28c44a980bb011a0a8404885c7015603d4293891f0ac9013e070821f08160f4402c82a1145207fc518895301762fb4046822f0b8e28b40488a27009e01e432682f30d1d01e6514807d02ba0b0c0ff808d054201e42938c1d104a24dc17985e3027503be01c83f91ad20f9a070c161144d03760ff853705a6107c0c240c5946202ec514815d011a0a84055858114a902ae6b4868e81231aa423d40798ed21db40db406d9462001c495883b12920e32003c89f000d013e0708a26800f28b40558e2100f21cfc01182a1011a081c03681ff012212a40d388a9114e016406286fb045a013c1368a3101ba001c16487870e4611d206ec1e50b5e11d2062c0ab00f21cfc0038207181e153a055c0790e7e016401182a1115228c4003808d045e1bec09281cf012301e439f80071c42069c45488a700b2008c04682a106c2289c5188a590156008c150873f00b2289c0f380c5007e001c046820704161aec1848ceb045a024451940ab845e03bc092827b19d6271c055409189522f74333407980b2008c04682a10316024444980231c4222a41b081151126289c07085530aae12a40d3808d06c2082410582230d76216c1d083090f160374205826b04ce01e40b28442822b066401182a100b2023411784f7144e03842a981a7030e0fcc08a82bd04b607a41548269072228a4062846f08d6001c01f82f107ce1a3c0b9888f1bae02a43b28784822b008c51380e107e60c0c1508059011a08bc27b8a3101de154c2ab84a9034e05dc53483c3078a28a40548515024a045419587c905e622f44ac818f07a202dc07f85370d590456011868f0a2a28a40d38a270aae0a8402c808d045e13dc0bb80e107e60c0c51880ef09520fe40b981a1016e1d944ac877f146605b4287844b022a102c43141a180461a3c0d38a271bae3414254847109121e8c688418b846e08b410381ff1452001c67541878046289c2ab81a704ce01e40bb8899146505de513841102cb106c0b0c1ed03150376046855307e60e7c3c5873d0681027600c8b93067e32c2048c059004602341508c0f013a05dc0b08843004628c449582a1112602344548e21181e229c2c28361012212a40d3808d054201640ff82c300fa037411780bf09f20d3c0c38a9d10b6120c0b24091812228a41fc8a31034e0a84244832b148603bc05b8bf30333068c5194091834228b42c78199067e210c2c28a2d04f60ddc2c78019079e01e4048891f1bce2a5c5194091881228b451880911842171c502814707e906862c284a9153a18bc0c3409d846e08b40ff8213013906660c6881b10aa247c2e38b931bd1061e42185af0e2d05860118a311256016415088a91c42303c4538585095200e420086a9030e1bec27c816113be21fc51485c703fe1ea403e8bed10b603741a78a9d009a154c1f98b05171d061e5188023011a0a8402c822f040e07fc62086bf1451037628880dc82ef008c3e588ff146225244958981114e22a422a417385921f9c6eb4161800e16a42a7414f98da347201bc023146228d401b8e1e82772bac1f34037946200dc09d8bc1006e34a209dca35006e04ec4f18a30827728b401b813b108a0cb41e3413b804a28a409d8037145a0364617413b827607fc41c8a2708b60a7c3fd8c8118fe07f40a781ff08b620e4513829f0ff6320463f81fd0a6e05820a7c391058e058209dc037145a244c4498025145207fc41c8a270336116c14f8a3d149605cc29e8a33029e0e4416285fd059228c449a880b118e1a74318813b064a008446f4173806e28b44498c3d004a28a428a8dcd1b9e1d5a0b0c69d15b1053e01b853f049614b42508893145207fc41c8a270336116c14f8c8118fe0234518869d1016087409d802106920c1425b83450bc2284a0a0cc2102ee146209dc1f31072289c2ab819b08b631fc51487a9043a06d409d8140810f086c51a40379072289c5198023011a021c51a8af7145a28c401b836106b2086c4a488310142321c575891d0521028651a84351b9217a201bc02315ee28b441c8a270336373c6e68553010e116c14f8a4b190231fc05081f3096e053c41c8a271466008c01b808715ee155c6e78dcd0aa602341d084f7014207cc5188a3518421fec6408c7f03fa010c4a4849f02c2145428987551451058618381e10789053e011808d074605e451983070b8e28d45188c211292264c3308c9d09ba)) (q (ReplayFast.packedGroup 6 0x2d6471c87210a0a1bfc6258e0b131e392469389a709ea35bc65e8cf5026e2f3466b80751c02338402b806318c901d61d980e114660c3c3908023011a00dc376855500fa07fc0748425187e29941d38c851976009407c813900ea28d209cc21d17ba090412540e1949e28a465c8425016e321461f80eb02aa299206dc0250062154c1f9821d1462024408d81a31716173a01dc83100461bb40c7899914660ab418784a1007628cc25081590062036c514403b8076247c5be85b5028604a40b1854501ba1b5409c87030e0212ac40d86a1067e28a4336807d050100ee011808d055a2664418818f031a1224241848d06560cc401d84831466128404e8339066e154c1f98a311a6205f439080f504a210f201dc03b025204ec0b186ed0fee00b45218d35051900ee0c78a3309420c3c04682ad133220c43768b6f05de183c082833d007616bc01a827f03f61fdc0ae8a310e0228a464b813d10020384440418d831e28cc250830f04e60234156818d133220c402d809d083e2a743038d7e831b154c1f98a310e42072c1a6817502fa063407a83a50c1e0bbc128835f1796113a0e5c18f14660c3c41886ed16ca2a74336813b0b5e181c0ae87f7005a183a0b1c0e70271036e187851302c62fd4223848501b6072a0c7ca2d031e28c2142ca31043221ac2a78129076e100a141ca2f0c960412124c8c3049109f6506837481af244c06b409d80360272053c0a7073901c6150807081a3034400a85e6845b082410f822c801b004c0068a2a84f7247467d4083926e020a13bc9b1146909be16e851e83271fb40c940bb8176289a092c025024a28d203fc68f00fd09b6230861e84d700943b94269935e2892133cd191455098e06c82b31469054e36b815281bb28ac06e8a3484ab0f1c51a4253982228d2128cb29146908de1b0823683df07bc51540478662011a126c36d0665092e10f8bb884930ae401142458e96008a11fc21f0f6a28d211ec21f14b108ee272830a846f171c45783a4822f045c5f342319456087c65280cf099a176c6364119994a0462116c29f0715088e5158b3b0f85087e22d80228383070451a406d80da28d2027c04f1469001e0038a34806300c451a41f183e228d204dc09b1469078e0f18a34815f02bc51a421d99d628d2012c0251469086e1718a34842b1e2451a421384aa28d20b3c1671469083e24c8a3483fb09f451a41fb85be28d20facd7b146907ce3778a3483d336bc51a41e797f628d20f2c443146906de36d8a34836b1e6c51a41b390ea28d20c0c181146903c60788a348363307c51a411d823a28d20d7ca15146906966d08a348347356c51a41a18ac228d20cfc923146906666a38a3481eb03d451a418f8d3628d20c5cc211469061e6168a34830b309451a41838ae228d20bdc6d1146905de5df8a3482db2ffc51a416593a628d20b0cba1146905764e88a348287195c51a41418b5228d209ec955146904ee4538a34825f131c51a4129915228d208fc9bf146904563b48a348223271c51a41038ed628d2077c76f146903ae4ee8a3481cf1db451a40e194662c1452882e1089d035e48f891d1a91034e51485ed065e1e12066c765018b18c40e340a796aa060a04dca2b0eca1f9443240978b6e28d2040ca2b05420e1a034ca271072316423c81df18da0c7c62e812c808b29940224039882a2aea014cbc514690026004802314561f2a004ca2d146a01a43f48631012e00e405480230052036406b83f1014e28cc376820104fe0b7c1908a291ace10d4141800901a6303c0018a31033a06945d283a9141500a65198a31010228d4011808d055a01a43f48631012e00e4054832d005200fc43e80470b5e10140708a010ce62f9420f830f0aa62aa46d080ea810328d4011808d007202a42028081040e0c843b2876d102a28a4015843507ce000c06285b68103008c51a8631012e00e405481330a2a0094514843506c6020404d83e70a7e000c48a85f50bed03162c889ea814f1db443d4047833e011a04dc32d004607ea04bc02306c2025c06680a7146a224c3b28a29080a023420a82ad025e026a053ca350046025c1b0832d080a26dc29f80dc812f008c04b8a3501ba1f2a04bc023007202a41918a350fd223fc48088fb06c2224c453889f0eda16dc4f58405011a169c02182ad1b4219cc32386c3027a050c1f88dc307e500e651a8069014e1db404b88fb0c5a00e2055c4a10cb5025e51a80a70ede1db404b80ab1a7a28b2055ca35014e008c3ac87651452081c15686af00d22b5419680c4812f029c0118a350eb21d945148207055a1abc0348ad5065a03140538023146a28c43ac808d0eca28a410382ad0d5e10143b7876d00d22b543f48631065a24d4316866f0cea16dc49385af0156000c51984a101420d8c1f380d3012e28b44438a6302860c441f985c302f60d041d240c588260d641238a32814f008c3e58d6080d328d41968023019a1054088806914521f943b2802510e203ba034c11100d1026e04682ad014e28d46d0855301360fcc6068d75146501a6011837100d228cc21a810280d3008c51a832d018a224c07380690119039e1b680a7082a21ac5198959061a25946ba838e818b04541b6802306e22f1c15680a7082a033451a8405011a04bc07380110006227c4548901090e26ec32680c5177a094c57740e781ce) (ReplayFast.packedGroup 6 0x53c0f3404f94621c8400a8a271546269c3708831131e2cc40a98617050a03b201dca31002a289c37080f11459007e516801f002a289c3708056803f008c00a8a270dc200ec5148055009e007c519404f809e05ac519404f944e094c5148a9f0fee07fc12b804e803f039c0c78015144e007c01d8055145a016c51484a9192e0c3c0b58853095a120c07980c70bad016e518872114520234370825d0e7e016c10380e701de057c16487b105622c845a4813e80b71b843fb4055945a00ec00a8a27047e023437080550e7e016c10387f680b71cfc5aa8cdf02bd015600f805b007628a404684a907e6013403a85c700de005451389991062063c54e833f00ca018442c88550bd6247c2c78b9315e20434158805503fa03bc04b85d702da12ac43487fc80eb063c00f805b07e60054513803b145216740468b47123e16d420f806d00df120c429406d815628ca02dc03b1452063c00a8a270b3a0234254805b09060c0c233406b8c7607d201dc18f002a289c00f859d011a12a437080250ace01e401881fb04260874016806b0b5e01341f98303145a20c436f805b0076120c244835f04160a5c6ac81db02f2112a035c18f002a289c00f86e103f600b40128567043a06640188079095228b4418899900d600545138a2d0dc200942b3821d00f2023411f832b0dc207ec1988a43045e056c2b3802502a600ec1fe84ab005206bc09d826a80d72a7419f809318260fcc2e3816f0346367a02dc83100b60d840d18c0b1a6616d202dc83f16fa34cc5a3403b90b6100451885d70121007e5168015144e2664418801f0032167404686e1079e00ec51480250ace01e410e805b06c22e2c52e8cc90b8e21445e1804303f600b40878a3300ee2a5a02dc06f00770f3c418809f03d2026417783bd1465005601d8059145a008c4188273055a023402d812902760d8424a8015040e039c2b3811f022206945148a310d3a12d44c980f100d6064424a804103d604fc089885280d7154c036809906c209cc02c83f30aa6083c20f8411083616d40f6891f02fe08dc07a8c9d02ea2fb412d82610d1a12fa00ac05b002a00b406e4015831e00ec516805b002a008c5188721027604a424a80f1013212d44b08361010a01d4518872104e601ac37d8229044a02dc4d08a3280d7055c42d815903220ab4028887d017201aa03ac00701b901b6046824f03a610341d0405180a20134035c8b307cd005602d813b025212541b08a2d04e620c4011803b1452009410e8a310e42264c70580b7043203ac00a84091b460f3c48f8cc914ba0f942e38859062e0ebc1cc8a410fba1edc432837d00da1e1c0ad81b306e607dc1fa40158076016c09d8129092a28b40118a29146203c40c887211c16063c25a8031004a0d84156807502b6055c00a803b004628b402d8a291462063c39084b5027604a424a80f100ea009410e80b701d60864705899304220d84046883103460c0c1e58c0b0b8e16d442c83170366107c1f283b1073234c41e18a4100a602a43ee836f145200140ba83f50bda034c3c2886d06d100561f9804d0e4a06141fc80bd005a02e400a806b01a102f60668a348173216c1f38a9d046a384c049406b80d605cc3fc4075831e001c0e3405b8076008c02d807500b20ab41038567145228c412f87210382313a03ac06f00b2094c01182ad017a07fc100405b945a20fc20f8273004620c45be8b6f00760234156818f00b628b441881e880b7016c2b381a5145228c439084b51466325c187816b1552111c05280f30502110202dc059011a0ab41298b470b8e016c5148c191462056c3908133096a264c4408a33061e05ac2b58d9d088100ee516803b0dda015e0788a30807700ec5168075145a09cc01d80230032007c2a9836110621024376818f055a015c04cc11d1779015e51480250ace026c3f2821d0c660f645198cc914ba1284187841f0b8e0794054809906de216c51883451326015a03ac83f00de107c00f8019146624d42a9838480df28a402dc0911461015e3358c12807728b40b086ed004628b4418803b0086294c020803f00ae081c03780e70ace28a43578a330a2610d46438ac50782175c6cf405780461bb451980db14521fdc11e807d086a0fcc1408bdd1b2900ee516827300461bb40c7803b08da1244238847308d2124c518872114660c3c02b818f14660c3c01180e70ace325c5148bf5089e0ab40468c9101e60d842eb87e9048e169c20f85b50ce61b8c48f8de50505015e68a805700461bb468a818f14660c3c2898a8317ea03cc12487e90fee0d8431981ff1b4e111434e8a0280af28a4012809b006202dc615802d0df6023406b85b5083e19b402d855307e605d452e403b945a09cc2fd8dbf004637446368df9031e360c01d8c5b00ae081c03780e70ace32945148cbb17aa28c471c808d0aaa13344928987189628cc7248c9117ce35bc10a8c0701821e3c65e8bd3141a1bfc67a829b04da04dc27a83a7179a299466b8c3f084a03a41538745048a075c37c8b1480af28b401d827300ae28cc011818f0dda12846488a29004a026c018819b14621dc410e89430e42046c42d817101720fca02bc0230dda3454516803b18b609cc2fd8dbf106237446368df9031e360c5f382490c2e1fa43fb8b31180e0b6c6818ca5139a18cc01b8b95146229241a88dd509da)))) (q (q (ReplayFast.packedGroup 6 0x2b640f0842a807f360c57b8a27033628c4004803f1c72016c0238a330942012460040839462006c71c805a80ff36fc0048ce7003a309c61f8425146238e406b40498046289c0cd82a1091211c40e180491aa5016e6df800919ce20246668301084a035a01fc023007e010403f83f2803328a4516801880a70024673821f194a002c25886fe809b02ec6948dbf1ade2394516800718da02a410f800919ce04ec6528cb9145200c45068015191e0c5467a8cbd1b06089c62d8a3102f60222018c00718da02a401b8a2919ba11e462d80198daa175c0bd8a30800f001c5188a290126073c003ca2d197202a410f8ca501762bdc513800702ae00640118c5b144e0e0c2148be709521dc4064841d00a6048a00cca0d0012339c05184d90146316c0038a2702b2013400c8023015202ec57b81a70012339c10f8ca519720e0c5068c8f199e387411081ef17ce16e417e83de8033008c0518ced0152087c513800702ae05640268d2915ee28c462d81a7011a00246738361194a0a8465c8993091211c423f80190062016c18187c903721aec3478be7101e10a40ea8a0d0202020a02dc0230012339c054821f194a32e41f9880900b6323c5f383f68147008c6768d6f0152087c513800702b2056c62d80bb1a5236fc108800919ce04a409d8df9194a00dc65c8a290182360c53280a3084a30fc1808c27062a312c6668a3700b632145f3821717a611540d782148147008c0548a27000e056471c8d6f0182360c05d8df90012339c65c8c5b08f208ec27f8d2915ee069c0688ce90fb636fc10885fb00b213d44728137179a01342388019146628c467680d3146e1ca40ad8129027628a422a81af1c92173410a8a4f03ae031c05140d78e5239242e68a4f0146075a069c7290042338404e40d1804602a410f8ca508f2033c65c8a49130e10a46678be7044207ba060c82719da0302063c02315ee128c62d8a270152069c10f8ca5054232e45e9880517ce032c165805300b632643d3400794621c840548007145a209c060ca31025204ec224404d815228c4094813b018228b45188721009903060038a2d017b209c390844881072f4c0c4404d804602f40548d2915ee002451385571462069c0468361145200944188993018212440638023144e02ec6948af7037a11a40548a311326055c046812902760d8415086350d1e013401180a9144e056405d8af708da055c347863508d228c44c9815b06c2247c205855b120e24e46f883091746020c2e38a8505ea28cc287850107a603ac0dd8882809b00c4026891d020a2e4c01a8c6915390136483804d16bd031e5928d5514fa1e4c11282210a9e0b34638843b0b8e06cc0c5840b15b2148c2808a328183008c05d8d29001202a457b81a7001a28c4513808d06c20064018891f018218d41dc8907083e198c5e58a328183008c0548a2702b234a457b80190aa6055c0ad8009034e00341b08a29004a2c946aa8a7d0fda089452e85c703660c5c0fb8a7b06f60fd40e1840903a22574179858a817b008c00480a915ee289c0ab81a7001a216a05dc0a900ef008c3e58af68033008c00c801d00ed02e62a885cc816f008c666851d00ad02a60048a2a813b0ad41d9409b90ae28b2004c631001102660eb82a6812f046c518409382f6175a047cb55011d0246187814481130e5c51a40858c4628d201fc03f004501e633f8192802b32945068015063e333c6688dcf1496278203bca2712ba02ea03acbab019e29244c3851d0299013e62c84eb144e04b40278795191e20e45fc404f994a013a037c44f094a01ae044834480cb291c58c4061997228a46368b7b130e334c66e4045994a0c7c022405b819604aa02cc8e504f1015e2818641145101566df85fb04f1013e62c8a2709d604b413e403b80b208bc0038086806305642a9818b0d9e0e92017c91f123a09a200acc8f074e339401b8c8480132bdc51680150012289c011883114621c840178d2902ca06c40cf8bc1080a34b41db8721144e1b8470589a71062263c011808d002a03b41ee85bd00761f7c1388711009e1ec2017c18f002a008c0048a270dc200bc514808d0061013e15082888077036413f40318046101451984a1065a104c2898a1906b202ac018855d17ea0fca018cd6b08fe2aea017c7cb013500b6026809d0bb9007e2a983f30316073200ac015144e007c5e9802c803f0054513801f005b06dc10a8a2c803f00c407380ef003e2f840f4401f945a007c01880e701de2f8400a8a270076063c0168a2914621c8422e89a70dc2067471c8a330a260c3c6e88cbb144a360c027823f1072316423c81df194a033c5248c6d025a0464686863d0a0a1bfc6fc82731b7e17ec0b18c91091e0a64510813b1002050c5f384f5179a367c48d8b971552029404f828101563384074842508c61be45398aab197e339468382190f4a24b40178a2d028e28d2018c015144e1b843dd8a310e422cc43e38a2d1062382c0a982850c2e263c4d38a40805b005451386e10136159c012803b005a34a438281b5117207c2016ca31002a289c512808d004a159c10e80310dc2026c01680790e422654048817b023602dc06f8be10bae35245a7891f00d628b44ad822b0b1e1c642cd404f945a0054513801f1072316423c81df047e329402780e70ace28a465d8555141a0e9c30f8c8517a6) (q (ReplayFast.packedGroup 6 0xa84046801516aa021c5184015800e28a401286fb156628c2005c00b14520ba2009cbd7000e02a45148b9b056e078a005caf700261224518802315ee02a406580150026002c150808d0a6628b412c80070a7e28a408a81030056241400d8a9110a2200405e802315ee02a4065800900260054103800b054202342998a2d04b2001c29f8a29022a040c0158905003614dc296880f057e007400b804b024228cc1f9842301160d5200ec02b013628c200dc023008618fc084401795ee35345194015800e28a401280148027008c0548af70012004c1ad8071040e28a4012809680272bdc0038a29004a004c00b8015826628c2009c41d0026008c05480cb15ee0a84046800b0a6628b412c8a31000600240548007145200940438133071204540818141144e00ac2c7899f10a2171c5ce8a328027008c05480cb0ee2004c00a8af700120a84046800b0a6628b412c8b3b04ce009c1f98a3306a6060c64940178046002405480cb0542081c246860a802b008c57b89330071004e0118af70012005c1048070801728c40118af70152032c0048ce7184e001400e8d6f145a087c0468dbf000e32941508a29004a021c099880f0462045408182cb0056004c6fc801b179a002c01180a9059631b45148007004a04cc08a81030056002406580870462339c6b7821f011a329401b8cb90352018466e8ce9141a011c01f8c5b044e00544728137025e07cc55a400b9b060c0c0058cf5197a33a45248c07022e0964148400b804610746c180a9019600241508007010e203c1658c6d145200940998115020600ac1678ce7043e329465c81370f9a0c9c61f8a0d14ca323c0058557016a049c552401b80462bdc05480cb0012001c04382310542203c1658a2d145200940998115020600ac00980211bf21a240188a2d00362bdc01180070152021c10f8009071228a40128771091211fc55987c90df63622023c02301520b2c0048ce7157e001c10f8ca51972323c47281370f9a24c40b3830117662f4c5d38ccd022e01ea010c023015200246738d6f043e329431c84ff18da17ec613800500420074516808d1b7e00dc65c8a29008e06a40308cdd19d228343ed8059002a323c113803f18b5011e054821f194a18e427f80071b0623a469382791ba233d419383e08037008c0548007010e004c6fc8af701960024150880f059631b4514802502660454081802b19ce00746b7821f011a36fc55f8ca5006e32e45138c59003600fc02384250e6e24c40b38bb317a62e9c08b84ce8037008c57b80a9019600241508007010e203c00d860b00e2123424287c88027008c57b80cb00120234202853f06b2105400980e307fd011e0118cb90152087c6528a2718b211e40ef8a0d191e35bc1808ccd0f960fea01fc0230152032c1508a291c3a291c60d85170a92165409a8259013500c6010801d1c723384394809c8037008c0548af70a5a001c04382a1043e28a40128a33060a1284244847f0e42295c627817d06920d2c07f844e8033008c0048ce7015200dc62c8cb90996323c5328c3f1bb22ed410f8ca508f2033c2758b7b19d232f467a8a21179a187c6668b151182231405c40138046004c00b82090445002e0048ce70152087c6528cb91452323c0278069183601e45e94007945a001c054821f194a31b4266800919ce002c67480311491002e0058a29000e006462d8c6d0fda02ec0968bd30c32006c516891d027600940a782150b6a050435f8d248017008c00d80bb0422011c20e8d831c7234a402681371bf22f346e88dbf0bf6002467380a9043e32940038c6d001612c41b080191ade1f6c6938521145a032c01b8c5b08f2337457b8a31025204ec65c8a29190a005401f8a65065601fc02b806c808f28b4060401b817608446fc8d29008e109409480a9043e00645188a2900361bec0928007145a00dc6368c5b08f2337465c800919ce2f9c6818015194a32146df8463016e346a023c0bb025234a4054821f003228c4514801b0df604940238e390c6a001c5168211009a04dc6fc8bcd1ba236fc2fd8c6d1972329401b8c5b00a6349c2908be70012339c09d8a330e52115418c859f1c9217345e98a4f03ae0ecc12280651635006e01180a906c200640238af7144e0f64347805b004602ec10883611a52011c0548019144e0f64347878b043e37e409d8129000e013409b8bcd15ee28c465c8037194a316c6368be71a06321423c8cdd1452002467380151ba236fc2fd80531a4e14845168e391ade015c00d8a37086e012401183611a5202a41ec868f15ee155c10f808d01f603dc02083a102920f241e682650aa5012631a802502621c8422a88311c161fcc4c780bd180a28cc40b8e491b0602ac0248cd714ca107c2dd8c3f14da2f4c21287990a360b0202dca991465015e02d80bd1b05011e5168a31025204ec05e8023015202ec0038019145228b46948211009a04dc6fc8bcd1ba236fc2fd8c6d1972087c652803718b611e466e80531a4e14840048ce717ce340c00a8c8515ee28c41b08d831ade299403f8083146e00fc1958e3900b610dc61f842514661ca405585cd0b76075c5e98057162900fe0118d8314ca01fc0418af7144e155c0cd821f1462023400482a1007e003c1048b7102ae08b45918dd71c7213dc07e853700b6010402f81c909221a3403181f900ce) (ReplayFast.packedGroup 6 0x8ca004c4f300110016286835d09e6138455b8004802f13cc2744013906e28ea000c0170a7628ac26884d50036005c29d84d109aa00640598001002628ca00dca27032e2de40a88a3302d21b3451487651871006626884c915cd004e0a88a2b16821b3400940178a7618c4515401594561d643df885e80272c9c3d9401194561d9451585c90fce2b943d6400f887228ca006c4e7152a1382003c53b000e1f14515400b900228c2004c35d09c1001e29d803c800b13cc10284e28003052c0004003945a008c00180091456002c06a800515ee01f41508a310e4204ec094845501b218d4108808d19c602f44c98a33050222ac2898bdd061e0244037800f1886107c2dd83e7120e001c48f83f31726170c019800c801f008c001821f03fe0a8412e80ad17da030c228400d806a2bc2005ca310046000c002813b025211540058a33145a0024515807d15ee2f7428981ff0542203c1088361043e023439080bd1326382c45588a3135a01dc1408bf5061e310c4b7823904860f9c2dd82331bca2a641ca8a5e801728b401180031466144c002812907f2002451582a115ee07fc4078211002228c46cd807d010214b416382bb02760d8422a847f1c16228c18783471c46381c5fa8a1a800b28c400180051779001e1ad82f31739001604a80070006008c0048a2b00fa07fc1508005101e08e443c8ae70406003c0d68a8a800f000c0118009145607fc519872119c6087c150808d0466002c00286fb17da056c00385c71501001e011800319c6002451581ff043e0a84046823315a2002c003892b17da056c37d8c4f10fe0edc14880130006008c0048a2b00fa07fc05088b5145a11fc017800c8027289c22e83d7002628b2002c003004628cc0048a2b00fa18d406a8bdd0009004e0118a27001228ac1508a6b1222246c2de859a801b1fd41f3400b92561bf2003c023000628ac10f81ff0542023411986fb17da056c06c85990f8614d45138d2f04990016011800314660024515807d19c61f2c14084a1061e2fd421e81771206107c49b8aa9013e01aa001caf7145a28c40118019000e28a40128133022a040c0158b7d00160054011800d017602a410f808d0542001c0438b55000a006441f8937145200940998115020600ac14884a9083e005c00984710912264c3908d33146e000c00d835b190e1a3c1a3808f0215006e01180a90542087c003808716aa00645be80051b52007c01684a6801b008c05480050176001c00c883f126e087c04682a10076056c0438b550b8e004c0048a29004a04cc08a810300560a4448d8b7d1272107c0d3800d038a03544c9872103660f4c26d800317e6321c13a8da900a1002e0c08ab28007008c0058be7002e2f4c0a680bb1bf238e4009800319722eac11d80a9043e329403a800919ce33a42828007003220fc49b86ff00aa13d4514802502660454081802b16fa00146c18161026e2f346df841f011a0a8401b83d9144e31646b78805042e01142128a33061e367406b400380062f4c00bc0bb123a00640038a29004a04cc04281430281000e01180bb0012339c054821f194a32e40058be700ea33a400e8d83000638540578dbe8007008c00c80bb000e02a451480250036316462d86d502f6021c0998103028200ac13d800316fa005a00ec0bb0032001c49b883e8037008c0048ce700162f9c054821f194a00dc65c84cb03110066011800514622bdc05d862f1452001c004863501520a8400c81c5004a04cc0a08a2d1466128c3158125043e1864046801b0522042c37d8adb032a01740478ad1030205e46cd897b062202fc23f81dd0895006e518862f1452001c0128133028220b451640198c5e18ac0038a29004a081c0144013817609544198012802f008c054808d000e0a8451480251462366c13b81bf02ae350a002c0071452009400e8023145a02ec00580af1ade36fc0048ce70152087c6528be71756033c6038b7b19d200dc65c8a0d18da001c4188291123a2f4c13788e50036001409b805300aa37e45e68521011a00545688b470b8e39244cc86d50dae246c4888a29004a1fcc15082070206050411784ab0006056c4c7879900321a3c1ec8a311c7206cc1e98c590546335c26d80171632109404c4019804628a405d8a2d0016001c4188291122200943f9891b00361b5c36a81030956263c3cc81a11b0602a4150821f015e023400a8207045e35bc6df800919ce32945f38bab019e301c5bd8ce9006e32e45068c6d123a2f4c13788e5000a04dc02980551bf22f342908ad10bf6374412c810714aa023c0df8c27003100760728a30800b008c4cc86d70176002c00388310522246c488891d002a2b44054821f011a2bdc51480250fe61fb415082630bf224d410d892d04b2041c52a88771546263c10381ab045e023c0ad81bf000a1c3438c80728037008c05480bb18da32e410f8ca500162f9c6038a0d0012339c5d580cf16f633a40298a2d015e35bc6df8037000e20c4148891d17a609bc4728055002a2b440468df9054228a40128a2718b628c41ec8aeb04da005c07280870f9a38e45e684fd003a02ec005800710620a4448d8a290fda37e40c386f10c5e169c2c484251c920b4400d401d8282000c3478c87014d006e6848426802f008c0058be70152087c01b8cb904de02dc180400b8046002c00380a9043e))) (q (q (ReplayFast.packedGroup 3 0x429d87e9145500065f489c9003e14ec51585390002004c51d883d003a289c29d8a2b0c6216dc3f48be8800328b429c84c909a614ec5158631003e20fc5b18d87083e007451380111452130c26a85250a5e1b4c00a80070daa15b44588a250b6e0ac44688b89003220b448f8b8104b61934005843b17261ff424d831115520004336401d945a20c429d8a2b0c621354261801d0a7214ec515801f16de2894156808d16aa0064269883f120a2df420f8b8b181602c41f98b93008228ec0828035154a37ba00fc53b114e22a44e581d8803b14ec51587591ac1000605280008037142c27040018002216a00cc4f3011a) (ReplayFast.packedGroup 2 0x165148205001e0034519400180020012004c0010011002e000800a801b006c000ce21000e28ac0008a290199001e0068a32800328cc000842d040a001a008c00f129200245194005840a0012004c50900110036216853b041a001e1ae8006801714241ae800c800f142400b40018a7628ac318801d144e)) (q (ReplayFast.packedGroup 1 0x60028a29000100160028a2b041a28c4516800c800b28b4002820d146200360088cf6800b28b4318835d09e628c467b80050dda1f9443282070021) (ReplayFast.packedGroup 0 0xc001145600140034001800a28cc216800109e6002400582070189))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x40008400800000000008000800000000004001000a090000020000000000000, 0x40008400800000000008000800000000008001000a090000020000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008400800000000008000800000000004001000a090000020000000000000, 0x40008400800000000008000800000000008001000a090000020000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400800000000008000800000000004001000a090000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008400800000000008000800000000004001000a090000020000000000000 (by simp)
  refine peel_all [53, 76, 79, 85, 87, 100, 114, 159, 175, 219, 230, 235, 250] 0x40008400800000000008000800000000004001000a090000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400800000000008000800000000008001000a090000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008400800000000008000800000000008001000a090000020000000000000 (by simp)
  refine peel_all [53, 76, 79, 85, 87, 100, 115, 159, 175, 219, 230, 235, 250] 0x40008400800000000008000800000000008001000a090000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
