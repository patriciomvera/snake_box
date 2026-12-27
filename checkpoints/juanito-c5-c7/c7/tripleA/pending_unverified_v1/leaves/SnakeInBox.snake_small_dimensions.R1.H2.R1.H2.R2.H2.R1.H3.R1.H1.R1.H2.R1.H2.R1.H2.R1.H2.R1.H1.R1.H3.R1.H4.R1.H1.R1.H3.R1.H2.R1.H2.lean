import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc3)) (.fork (leaf 0x15626c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe8dca252)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x113e2026a)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xf21d434865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd5da4246)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d498)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1a624c29813)) (.fork (leaf 0x1aa2644a885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf45e1258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xca58d240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x11f637270)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb255d2b8)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b414)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x134e624c2)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 28 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 37 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3205404805)) (.fork (leaf 0x1a626c4a893) (leaf 0x148860))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc357f2fc)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1378be)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12581a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x12fe584ae)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x820f41882d)) (.fork (leaf 0x1422644a819) (leaf 0x1508f0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf85e93d0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd159b244)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x125643274)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb7d68236)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10de14266)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x13f6774ec)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 20 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a2344280d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xec5d1254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc057923a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1368bc)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1d232454889)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1005f925e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x12d653278)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2644b887) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15422805) (leaf 0x12d82a)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xcdd94242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x12263d272)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb4d622c2)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1338b6)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1408d0)) (leaf 0x1fe3dc7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 35 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13225449885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xc6d8630a)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1388c0)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023f4788ed)) (.fork (leaf 0x1c62cc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x106605408)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13e8cc)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x19a32c2684b)) (.fork (leaf 0x13a26c4581b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfadee3da)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x123896)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x128649490)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11c888)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110e1a268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe6dc6250)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x15222442809) (leaf 0x145683286)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x73)) (.fork (leaf 0x15a2744888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeadce252)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbe57523a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x114e2226a)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231444885)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfe5f525e)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x124898)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13225c0c817)) (.fork (leaf 0x13a25442815) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x139842)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11a884)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x10a60d418)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x13766727e)) (leaf 0x2023fc7d8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 38 5 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11e21c07807)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf0dda256)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x11b62f26e)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1c230450899) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x105603262)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xdb5af35c)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x130e5a4b2)) (leaf 0x2023f47d8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x820fc1e83b)) (.fork (leaf 0x1762744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf95eb3d4)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd259d338)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x126e4648a)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb956b2d4)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x134838)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x14267d284)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(prev h 36 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622444788d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeddd4254)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11e88c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x117e2826c)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822844e899) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x101dfc260)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x13d84a)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x7a0d416825)) (.fork (leaf 0x16e25c49817) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf75e73cc)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122814)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13a8c4)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6d662ca)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10ce12266)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x13be70280)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 20 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a25449885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12c8a8)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x120810)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11e635270)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb0559232)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x108609264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x133e604be)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17626c4981b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12964b494)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbbd702de)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1358ba)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe7dc8250)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1448d8)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 3 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x6604c)) (.fork (leaf 0x15a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe9dcc252)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11d80a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11462126a)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1021fc3886f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd65a5246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x1fa3d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1322540c815)) (.fork (leaf 0x16a2744a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xcb58f240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x11fe38270)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c416)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x13f8ce)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x5a09406805)) (.fork (leaf 0x1a626c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc3d802fe)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1822844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1318b2)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdadae24a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x1306594b0)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1021c420831)) (.fork (leaf 0x17627c4e89b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf8dea3d2)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x126645274)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb85692d0)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10e615266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x1428d4)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1478de))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xecdd23a2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc157b2f4)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x116e2626c)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1722d44c895)) (.fork (leaf 0x1c22844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x12de54278)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2644b817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf6de625a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xced96242)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12363f272)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb5d642c6)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x10c611266)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12781e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13ae6e280)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(inc h 35 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 20 2 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 39 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xda1341680d)) (.fork (leaf 0x13a25449885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xf25dd3b8)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc7d8830e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x11de34270)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x119802)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x107607262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdcdb2362)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13365f4bc)) (leaf 0x2023f47a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x128e4a492)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbb56f238)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x111e1c268)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe75c7250)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x146685286)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 37 4 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 3 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x7c078)) (.fork (leaf 0x15a27446885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12a824)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xbf57723a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11562326a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x19a31446885)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xff5f725e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12ce52278)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14226410819)) (.fork (leaf 0x1aa2d44a885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf5de4258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xccd92242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x12163b272)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x10ae0e41a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x13866927e)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1322240c809)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf15db256)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xc5d84306)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11c63126e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023c4708d1)) (.fork (leaf 0x1c629c528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105e04262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13165b4b4)) (leaf 0x2023f47d87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xe21a428849)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfa5ed25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13b8c6)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xba56d2d8)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10fe18268)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe5dc4386)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x19226444885) (leaf 0x143856)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 6 2 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 36 7 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 15 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2a04c02803)) (.fork (leaf 0x340580a012223044010) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xeedd63aa)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc257d23c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x118e2a26c)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1722dc548a7)) (.fork (leaf 0x1422744c821) (leaf 0x158900))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x12f65727a)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe21a418829)) (.fork (leaf 0x1422644b895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf7de83ce)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xd0599244)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x124e42274)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11b886)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xd219431845) (leaf 0x10d613266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x13e6754e8)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf3de0258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc958b240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11ee36270)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xb155b2b4)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x108e0a412)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12689c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1346614c0)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1422744d895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd55a3246)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x129e4c496)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11361f26a)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x129822)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x14968b288)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(prev h 37 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x64048)) (.fork (leaf 0x19a23445885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe95cb252)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x113e2043e)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1021e438869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12f82e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd5da4346)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x420740c815)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcad8e240)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x11f63746c)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb2d5e2ba)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c264)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x13f84e)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 28 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xefdd8256)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc3d8023c)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x119e2c26e)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c23045089d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x131832)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x12589a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x13065927a)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xe21b41882d)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0xf8dea25a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x125e44274)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb8569236)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10de14426)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x142854)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x19a2b446885) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xecdd2254)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc0d7a2f2)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11662526c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1422744c895)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130830)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd85a9350)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x12d6534a4)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x820f41081d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12d8aa)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xce595242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x122e3e272)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb55632c4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10be10266)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe0dba372)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x13a66d280)) (leaf 0x1fe37c5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(prev h 35 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf1ddc3b6)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x11d633270)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023fc7e8fb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x106e06262)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13365f27c)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd3da0246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x128e4a276)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbad6e238)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11161b268)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe6dc638a)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x145e84286)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 10 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf3)) (.fork (leaf 0x19a2744888d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeb5cf252)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbed7623a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x114e22442)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x13a25446885)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfedf625e)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd75a7248)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12c6514a0)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x16e25c1b817)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf55e33c4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x121892)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x120e3a272)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb3d60234)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10ae0e264)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x137e6827e)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb21240c809)) (.fork (leaf 0x1a62cc4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf0dda3b2)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc4d82302)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11be3026e)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1c230450891) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x105603404)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19231c24847)) (.fork (leaf 0x13a26c4981b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13b846)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb9d6c2d6)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10f617268)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x15226444885) (leaf 0x142e7e284)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a22c44888f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee5d5254)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xc1d7c23c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11862926c)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1722d4548a5)) (.fork (leaf 0x1c22844e899) (leaf 0x158880))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1025fd260)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd95ab354)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13d8ca)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15229c14827)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf7de825a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x122894)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x124641274)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x11b806)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10ce12422)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe25bd24e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x13be704de)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a2644a885) (leaf 0x14b866))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf35df258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x120890)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11e635468)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb0d5a2b2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x108e0a264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12681c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x13466127c)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1ca38c32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd4da2342)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x129e4c276)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xbc571238)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x112e1e26a)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xe7dc838e)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x148e8a288)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x70060)) (.fork (leaf 0x19a2744688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea5cd252)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11d88a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x114621440)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfddf425e)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xd65a5348)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf4de23c2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcbd90240)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x11fe3846e)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11a804)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10a60d264)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x136e6627e)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 47 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(inc h 38 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x9a11406805)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf05d93b0)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xc458123c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x104e02262)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdb5af24a)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x130e5a27a)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf95eb25a)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd259d244)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x126e46274)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb8d6a2d2)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10e615428)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1288a0)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x19222443885) (leaf 0x141e7c284)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x12223c46889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xed5d3254)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11e80c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11762726c)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x202384608a1)) (.fork (leaf 0x1c23045089f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1015fb260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd8daa352)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x12de544a6)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1c628c31823)) (.fork (leaf 0x16e25c49887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf75e725a)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xcf597242)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13a844)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb65652c8)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10c611420)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12789e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13b66f280)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 35 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 39 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc8589310)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x11de34466)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x119882)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x132834)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdd5b324a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x133e6027c)) (leaf 0x2023f47a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1b62744d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfbdf025c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xd45a1340)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x12964b276)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbbd70238)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13583a)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe75c738c)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x144858)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 37 5 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 3 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x7f07e)) (.fork (leaf 0x19a27446885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12a8a4)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbfd7823a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x115623444)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2944a885)) (.fork (leaf 0x17e27c4d88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xffdf825e)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd7da834e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10c17b) (leaf 0x12ce524a2)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf5de43c6)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcd593242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x121e3c272)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb45612c0)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x133836)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x140850)) (leaf 0x1fe3ec5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(prev h 35 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x11e22c0780b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xf15db3b4)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc6585308)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x138840)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023fc708df)) (.fork (leaf 0x1c62ac538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x106605262)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13e84c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xf21a42c849)) (.fork (leaf 0x1b62744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x128649276)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x11c808)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110619268)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe65c5250)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1438d6)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10a20c02803)) (.fork (leaf 0x1a625c4a893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12b826)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc2d7e23c)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13783e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a9)) (.fork (leaf 0x1822844e891) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1035ff260)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xd9dac356)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12fe5827a)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b22644b895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf85e925a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xd0d9a244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x124e42482)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb7567236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10d613424)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe35bf24e)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3205c0a813)) (.fork (leaf 0x16a2644a885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3de03be)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc9d8c240)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11ee3646a)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10960b264)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde5b524c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x134e6227c)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d638c35863)) (.fork (leaf 0x1422744d88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfcdf225c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd55a3344)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12a64d276)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbcd722e2)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x11361f43c)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1298a2)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x149e8c288)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 37 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 28 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388c70c89f91c6627ec4f08e31139a26cc715891f126238bc4a0895112c938ce4f389e5109a2622718c9e713ca26ec42a89bc9c5f386c70f8cbb1c32279c4f289b3136a26844d1899512fe38ac48f8931128225444b0895912b602d423e87f49c57268c4d089e713ca245c48c80b708fe1fd2714cdf11c52278a6f8c9d51be2275a714ce291c46389c4e889d3137626f47158963130632dc4d98e2d934221444d14cb7996e2662715c9bd13762564423895a9c4f388c71389689c47388c70c89529c47388c65d89429c47387c71189329c53386c7144e1f9c36387c4904e1b9c3638744864e1b9c36389470b88f711f223bc47888e1119a231c41188c89c5338a470f8e231c4e386465d89b9196e26644db89a313422484499894312a625a44c1896312ca25644ad8951128224c448f8917123202e424087f4996f389c70d8e1d1c3e388c65d8e191a7232dc710896711ee2604486899b124225f449989631286254a713ce271c322552713ce2719762512713ce231c4e24d2711ce1f1c46249270fce1f1c3a243a70fce1b1c3e23f270dce251c36238a712c8db1bd62372710ce21131138a67148e191976389c7118e1d1c3e26744cf89891a72260465b896712aa251449a8925121e23ec710c8ef105a23c265bc98912b221144ad4d39931225bc42489709c5338a47118e271c3232ec70e8e1b130a261c4b789711a72243c4928935128a25544b3896912b2254c4a189331242243465b88e311ee02144774cb791b632dc46e4d399c3e386c47d88fd11e2238c69c88dc9c5338a470c8cbb1c4e388c70e8e1f1c36385c4b5896d12b225544a289351246249448b890f11f623f447788e50032231c4664e239c3a388c4884e1d920a37b44834e299c3238a44ab4e19929237dc4a54e29997638a44a34cbb927237bc49d4e299c4e38a449b4e279c4e388c4938929122e24444828cbb120d38a67148e27125538a67148e19122938a67148e1d120538a67148e2111d938a67148e2511b138a66578cad1189389e70c8e231225386670e8e19120138767108e1d11d538867128e2111ad38966568cab1185388e70c8e1f11fd386670e8e1911d138767108e1d11a938866558ca91181387e70c8e1b11cd386670e8e1911a538766548ca7117d386e70c8e1711a138666538ca51179385e6528ca31175384e7098c6a9c2b31a4709c80918cd381e7038b549c23381c5a94e0f9c0e2d42706ce07169d382e7038b4c9c132d2c703c7ff16913816004887f0015380e004887d00153806004887b001537fe0028877000d37f60028875000d37ee0028873000d37e60048857001537de0028841000d37d6000883d000537ce000883b000537c60008839000537be0008837000537b6000882f000537ae0008829000537a640588011035379e40487ff10313796400880b102d378e3ff8809102937863a6800a9bbf1d2c0054ddd8e92002a6edc747001537663a2800a9baf1d0c0054dd58e82002a6e9c73f00153746395800a9b9f1ca40054dcd8e4e002a6e5c72500153726391800a9b8f1c840054dc58e3a002a6e1c71b0015370638c800a9b7f1c5c0054dbd80161c540044dbb80161c4c0044db980161c440044db780161c3c0044db580161c340044db38dae001a6d8c6d5000d36be36980069b5b1b440034dab8d9e001a6d4c6cd000d369e35d80069b4b1ae40034da38d6e001a6d0c6b5000d367e35980069b3b1ac40034d9b8d5e001a6ccc6ad000d365e35480069b2b1a9c0034d938d4a001a6c8c6a3000d363e35080069b1b001c34f80049b17001c34e80049b13001c34d80049b0f001c34c80049b0b001c34b80049b07001c34a80049b0319e40014d7f8cee000a6bec675000535ee29880029af314bc0014d778a5a000a6bac52b000535ce25b800a9ae312d40054d6f8966002a6b6c4b1001535ae257800a9ad312b40054d678926000a6b2c4910005358e24780029ac310b40034d5f8856001a6aec429000d356e21380069ab310940034d578846001a6aac421000d354e20f80069aa3106c0014d4f8832000a6a6c4170005352e20080029a930ffc0014d4787fa000a6a2c3fb0005350e1fc80029a830f940014d3f87c6000a69ec3e1000534ee1ef80029a730f740014d378626002269ac311001134ce18780089a630c340044d2f86160022696c309001134ae18380089a530c140044d2786060022692c2eb0011348e17480089a430b9c0044d1f85ca002268ec2e30011346e17080089a330b7c0044d1785ba002268ac2db0011344e16c80089a23002416b800a9a1f002416a800a9a1b0024169800a9a170024168800a9a130024167800a9a0f0adc0024d05856a0012681c2b300093406158800499ff0abc0024cfd855a001267dc2ab000933e6154800499ef0a9c0024cf5852a0012679c293000933c6148800499df0a3c0024ced851a0012675c289000933a6143800499cf0a140024ce585060012671c0050502001a670c2730001337e138800099bb05cc0004cdb82e2000266cc0f10011335e077800899ab03b40044cd381d60022668c0e90011333e0738008999b03940044ccb81c60022664c0e10011331e06f8008998b01840024cc380be0012660c05d000932fe02d8004997b01640024cbb8082000265cc03f000132de0148000996b009c0004cb3804a) (q (ReplayFast.packedGroup 6 0x15e27f0c6450c9a204a7efc2190ba61fea7eec8070dc21c0a7edc215043e1ff47ecc5db0ff13f5e02980c49fab01d403180a29fa738e42b94fd18c42189c7be4fcf81623c6c6f14d99900e1c0c6cc86fe997320141338cb904dd3f362e886089f673ecc3c587f89f971fe40cd81c69f93099c4024fc7999e04fc72c87fa9f8b048c6f34fc3853a378a7e0c80d00fa01d46f18357053a0de27a8ce2f00963d427b1cf630ff13efe0318fbd80de378a7ddc7950716203a7dcc74f0f893ede13488049f6b0d9c4064fb386de203267cc0cb0fe93ec64028fb1100e1a34401824504ce33e41364fb18d2609e44014faf89461fd27d6c7f91f5215440cd87fa9f57027441080a09f5307143fc4fa78bb217443fc87fb033607127d2c88106f13e8e26087f69f43077c3fd4e4181fe39027cfc80f041a0d9c7574f9d8d861afc6f24f9b8fea122444584869f33058c0b68ccf1a56379a7cbc0c50fe93e5619281629b7b36f46da833f1f02203a7c9c7f90a8a179c2ca4f91841a081c107880f0ff61e4c3ed4f8f901e1e4c2e887e50fb53e3614f82a5100e200c346863a9f1712243fa4f8983ce08241214f878ed61da46f44f858dfe201a7c1c1c30ff13e063b887731bd13dfe2f084d90b31351e3fd87f508da121c6a385be9efb119423688129ef7079c7bcc209047d3dde3fa8f231bca11a42444ed789a63b5a7bac4050812204a7b9c86104753dc640386ff115e1c1a7b7ce3900da15e27b6c7f3081e184c1ea4f6b8ff2087c7ab4f698206132c3fb4f678ff6120428885be9ecb08541048f251ec715143fd4f61888a15c27afc8070cfa1b8c3834ed98ff23b642ca4f5d888a131c2bc4f5b83fa05fc19181629eb30a8c4014f1586aa3c540c484f49eaf07043fc4f558fe6209c00f87f29ea71a0c31c4f518fea128c2414f459e8a2fc27a1cf43187d3d3e7a28bf29e9b3d145fa4f4b9e8631027a4c7f51e8f11cc2434f4597da37f45f74f439876380c61e4f418ff208340e04f3f9e4637942a485789deb142477a4f338ff208347994f3d841a1fe41068209042a1fec2a285929e173c2c6024f3b9e16301a79ccf0b18113cde62c833f18b53cd62e585d10ba61fe44078f3386ce0702798c3551a2a3ca2797c7f50906121c6cb8d551bc93cb63fa8f231bca11a42424f2b82fe08fa794c3370666379a793c5d10c153c962e187fa9e4710dc2258de49e4307243fc4f1f9bf60d5c1454f1d901e0eb478283371bcd3c6e23a80b30ff53c663fa849b090d3c5e3fe84990c093c5642e83549e271a0c37f4f1185360a5c6f14f0f8b96182a786c4e1023a1fe26f6cded001e010a785cc011bfe300a784c4a90b521812758c50d1d613c1e10682429a4f349c698816a9a5334a469a816a9e0b0eb469683b09e07062c0f681b09e031fcc036810700353bfe3b187bc9dfb1ba46f24efb8fee03d40878e549df305f42a187f69def1f644074ef58a0a37a2779c5450aed3bc602587f29ddf15142bb4eed9a46379a775c03507e21fca774c3010fed3b9e3b2832710093b9606c849d0fe93b8e6d28ee19aa6379276fc7f90b2a163c2a48edd9b4a379276dc6dd1bc93b667568ed789be37a276ac20704323992769c23b10d208e2768c8070dba1c12767c691100d3b3616286ff1d971a0c4024ec985f60bf43fb8ec787ea13d2762c4cd097e37a2761c701100d3b0626284b91bd13afe08681629d7b05ac75dc13f1d7305146f34eb78ff61e6c23d85c29d6b014c4024eb38766203a758c50f028637a47018de69d5f0ec44074ead8ff2134c2a385949d571ff406b86049d5318143fe4ea7994232c2752cc9f196138f671e8bcc9d4738f45e54ea19c7a2f2274fce3d178d32de65b8a909d3b32dc5474e9b996e2a3274cccb715153a5e65b8a889d2b32dc5434e299c522872715ce2b14113a4e7158a069d2338ac5024e8f9c56280a746ce2b140137c66f889e09d1737c44ef4e899be22772743cdf113b53a166f889d89c4f389c4e74e839c4e2732711ce2313613a0671189ae9c3f387c4bd4e7f9c3e25e271dce3b12bd39f671d895c9c3338644a74e7b9c32253265dccbb127d39e665d893c9c37386c4974e359c6a247273bce351235387670e890a9ceb38744844e259c4a2382739ce2511bd385e70b88ce9ce3385c4664e6f994622e2736c80b0f4539ae404838c9cd320240d04e678dfe201a732c60b0ff9398e2c381c69cc3008c3f94e5f8a8a396472ec3670ff1396e3fd837f027e067c0f04e598a8a154472bc1c70ff1395609b87f69ca7134426d8de89ca31ff40fc823c9c9f01f40338299014139363fd84730f3616fa725c7f70ec20bf427d8e4989ae139c6f44e478dd21af2722c7930f81390e3ad875d01fa39060bc8162996732cc4084e3f866a0ce46f34e3d978637d45e24cb7950637cc5424e279c4626d47138cb69c6f01fc04087f91bc6116c6fd8de49c47387c7118e369c4f388c71389829c3f38ec70f89609c47387c71189649c7725644ad8e3980d61fd422480710fe538de4bf8995132e34e44bc4e1f9c3e38644a84e1f9c3e32ec4a04e1f9c36387c4984e1b9c6a386c48f4e35922e2464717c0550fea104402887f29c5338ac7148a0a9c5727f46fc89fe9c5338a47138e2313f227947198e2b133226044c1896f12c6020c4ac4e2b9be238a470d8e1f1976) (ReplayFast.packedGroup 6 0x1fe28bcc5950ff145de2c887f8a2eb12143fa51738e0e201a8b8c703100d45be3848806a2db1c144034df59bea19ea8b5c671100945a66ff86d8a2cf37dc2174e3780ee38da8b2ce030e59458e31e8802a2c30ebc407515f8756203a8aec3b5101d456e3218802a2b3380438f4def9bde015a8abc23b0ff9455612087fca2a708fc3fe515189fa1fda8a7c2390ff9453611e87fca29713dc3fb514989fe1fda8a3c4f50fed451627c87f6a287121c3fa514189061fd289fc48b0fe944f61ed87f2a2770f643f9513989f61fda89bc0c70fe944d606487f4a26709ac40251319bf60a2a897c26f100944b637f8806a257006c3f951299bde1072893c6411005449631d8802a24718fc40151218c72200a6e5cddd1b95447e3fa911d89461222758c14b1d61446e0bf831f02c535b60c885530ff135ae3fd8d6b1ada171288cc1f7020e058a68cc16702c6051409f8d191bcd445e3fe84a30c1144563358804a22700cc04d51118d1a1dfa887c7390e6637a2886ceeb07de3f543f9510b80ea01f46f151099bf61aaa883c207041a1fec3c9880ea20b33dc67f8ff6a20720344078367068a3aca880c207041a1fec722880ea1ff20341e0908786ce428a6e5cdcb210d3ece3fb859d1dae13f2859d0b31f6543f617d87f6a1f737cc0ba50f98a8a3eb2712ce2511e9418e8318a96a1ef418c54c50f5a0c62a6a879cae915d943c65748aeea1df2ba457550ed96222c52875cb11162d43a65888b12a0c3418459250e7a0c22c9a872d0611645417e82f8be6a1c7302c606505da0ba30da82dd05b1889416682c8c4ca0a7414c6385039a07231e282ad055190d43868318a9ca1bf418c54f50dd95d22bc286dcae915e543665748af4a1af2c4458c50d596222c6a869cb11163943468308b28a19f418459550cda0be2fa2865d05f17d543266058c0ea18f302c60850c5a0ba30e2861d05b188d430682c8c4ea17f418c55050bda0c22cb285dd055191138ae7158a1aa173414c63950b7a07231ea714ce2914693b1e3fb85a71d8d3ad63af8eb4a16b425c2b8844d1bc933b667a8ced014142ce1b4880ca16338bc029804b100a1fcc309866aa15f1d743ac8eb502c542b61e983d1102542ae01c803b0c7142a6029832f02c541f640387e320f9429e26384c10fe6012c75f50a5898e1fca851c379101942863658806a13f132c2638ef11eb542761f783f70fe6426e032809a9ad31fdc27b8d6909e942662a084f4a12f15dc6ab8570a12b3b5c6f484bd09f1424e7178053090542466e58de8a11f201c381908d8906121c6d68f22a117081c11f508981ee33540d850879ad637a2842ced70b21420e26384c109961fcc0258164a1033b5c27f507f88e63c9283ec6dd0e0541ee2a38578a0f337746f45077901e0dfc3fd50759aae3c926adcd591ab63c92839c5450af141c623484731bc941be1eb87f2a0db083c2f587f8a0d71f8c3e0506984a60964408506799f6341c064506599ee340c0644e838fee167477984fd0f023b5a713c0d9094e1fd2738c7f5100e3d2438384830dd23c8a719c7f3003620740104df18946129c11c4e1d9ab2379271ac0af1bc5385e76b85949c4338844c84e299c5238ae7158e171c3e38ec70c8cbb1c3638d470e8e2511ea23bc6f889f513ca39fc044896e9c2f385c7118df113ea38cc4c84e179be227dc74589f51c622722710ce211a7239fc4c94e219c42389447a8e1d1c6a386c65d8e191c7634e44ba4e259c4a385c73788b7116a39c4463881f119137c66f88e271d02268c4d08e83137621444de506395263be454a5061a0c21fec83187fd1642082c58f5061a0c2203c59085e9163d418e5908fdf163d41865908fdb163d417e5f18dfb17c941766198e011869416e80f8c42a0b331247028c4aa0ab320c642905520af1e743fd5055990a3eec641505398da1e14637503998ea31dc81c8fb39f66203a81cd039101941462188de4a09f3ca4759504d87de131c27a4fff82d60d5468c80f71ffd412e5ab861516b141265b58b6d0c5e188c409504780f201ec4085045898213d2821c10702c93e8e7d18ec8a083164c3fc503f87de1fca819c349069e059a817c7fb0b9640ba802d005206540f66ff8de4a077152c0cd87f8a07331d41b48c76a06f1fcc81ac0f902163ca2819c3231fe940c66498c96a05f15147924fe98a8a3fa2816c1e10ff540ae6618de2a0530cac6f350279a360d52812c16d106a05aa811ca1f09c22882810c4dd10253fd67fa816aa03f0bf4406501d900a19bc454866ca0370f543f95019901e3ecc80a50179c3a38d2806c7f50096403280ac7db101d404e5ab861f16b1400e30987f2a00f401c8015011889e114c6f2500f82ca218c0b6500d80e63e5a805c7dd101d3be60c08ef90ff93ebe0fe82051f5e1ff2804c1830646059a803c805111a19ca802c50f028e1fea801c66f10093f663eb880e9fbf3f7c7ec50018fee130c1f784f49a5b0d546968fff9a36379a7fec36106b21f0a7fdc8070fe23fe634686fe9fef2014135882704dd3fd641281669fe717442ec87fb03161fe27b0c4c71ec13fc6305860d01b2090a7f7cfbd00fa02727f6c8070cfe1bac3814ec985f23b244014feb814a02ac6f14fe98ff2172c2cd85949fcf1fec0ee8cc303c13f9608a810f1bcd3ef67d5809b107e3ef27f1c18b0336))) (q (q (ReplayFast.packedGroup 6 0x3f40d851d787420e947d451d5902637ac40851d382f2090a8e8c7fb239f3ac48bf51cd9736192c5cc51b396fa2de48d791b2a3873ac48e151b397222e345d38ba31c763a545eb8bd5236639dc6138e7aa0ef172c2ec9076a39704e46f351c986f60e048e3c80f0ba21fea8e2c52502c5470e2a2917ea38300dc3f951bf86da428a8dec7fd0796453a8ddc2a11019386e13f8802a0a7102c4095059970e2e8282dcb8717393d2e5ae8b6e9c1b2d745ba50cfa19e3832872d0e51c1938268678e089e77439470450f1957643c2877cabb21dd431e8638aa8a0c7418c5544f0b947a295a874ca3d14b939e65098a249d1b284c5154e219c423a32742ce851d1943d687a8e7921d2433e8678f4d9e9a3c2c79d90c7a18e3d0e7a18f4b2187430c82d508f9b32423a861d0c320b238867109052a117422c3fe4e259c4a386a73ace251ce9387e7128e1ea36b38948da50f59c4a43d273cce251cf143a671290e8a19f38948674f4d9c4a3d32785ce251e153cee7128f3aa18f38948634f439c4a3d0a7a5ce251e95416e712905aa187389486150599c4a4162829ce2520a5405e7129016a173389485c4e219c4a38828dbce25236d39fe7128e7ea3731e9c3d24e2384420e3a70fce1f1c4546d670f89aaa36f387c8db4e7f9cfe46d273ace7f1ce9405e80b89a6a17342e44d34e1b9c36269a8dbd017135946d685c89ac9ceb386c4d64e219c36388285dd0bb191d384e62f8e12a18b431462b4e7b9cf6315a865d0cb1ce9386670c8e74a367432c60e51b19c32307271ecbad1c7939f65d68e7ca35f2eac73e51ad97022e528d5cb7f172946a65c08b969c0f381c5b450d39c0e2d9a870d0e116cd436686c90d2a17b42f48695061a1b241828d3d0bd20c1469655a8acaa0af2ad45664cb794ce32da860ca69196d3ce65348f389c5338a45274e8b9c522932740ce811d15388e71190c0a02f405c4c64e1b9c36263285cce1b217139be6488c969ce7231c7394cbb919239ca85bc8c9216d417682e8c54a19b433465d4e75a19a307a73bd0cd1831417e82f8c169977417c60d4e1b9c3625d270fce1b1c3d405e70d9016a177320485d505598fe4152709cc651c2538566318e14a18b30b48624e7b98564312865cbdb219538665ec90ca9c7b2f0471e4e7d977e38f2751cbbd1d4538ee5dd8ea29d432ee47504e95976e3a8274fcbb51d3d43de5d98e9ea1eb43d45b84e799cf22d7a87ace7916b5381e5a38e06a1c32d147034e119686384286fcb411c21383e59f8e0ea17f2cf47074e0d96763832705cb391c1943a68748e0a9c132cd47054e799cf23822874ce79166d434e58790d2a0c32c3486950d596164352873cb0921a9435e58390d6a1a32c1486b50eb960643aa876cb0121d5433e86790eca1cb2bf48764e799cf24392867ce7915fd436657390d8a17b2b9486c50db95c6436a7a2cae121b5437656f90dc9e9f2b7486e50f195b643c2879cad921e13d367a690f2a1df2b548794e799cf243ba7a6cad71cf339e455c4f0b957a39e673c8aa69e7739e45554cb794fe32da79cca81196d3a7653e8e9ca1c729ec74e4e9b94f23a6a864ca771d353a6653a8e989d2f29cc74c50c7a18e3a5a831ca6f1d2d39e673c9062a18f29c473cce7914a93d0e52c8e799cf228ea7a5ca3f1cf339e4511505b944e39e673c8a10a18739e450a4e9393e63a4a747c9f11d253a464f78e90a0b341647474e8d93d63a3a73cce791d19416673c89ec9d17272c74550c193923a2a744c9c71d113a1e4e28e88a0a7414c7434e8593823a1a73cce791d09414e4e18e799cf22692710ce791351387e70f8e209cff39fc7104e799cf2262a85cc98f1cf339e44b950179cf225da712ce25202d3a9664d8ea4a07332747524e73916a39ca85bc8b71ce5384e70990b69c2b385481c4e139c2642e270ace1520a5431686290c0a0bb417482c50c5a18a430a82ed05d20b543168628f4aa0bb41747a150c59862431282ecc2f20b9432e86590c6a19b4334864505fa0be438a865d0cb1e7143368668f3aa0bf417c78550cba1962ffa866d0cd17f9417e82f8bfaa197432c7a650cda19a3d3a82fd05f1e89432e5f090caa19b2f7c866505f97ba417a704cb331c11434e86990bca1ab435486750d7a1ae4342875d0eb21cd43b68769060a1cb439457d90e8a1df2b4c8774cb7996e42fa74ece9d21bd3a6e74d90e09d333a6487a4e979d2e43da831d06314da3a52746c9e91d193a164df8e849c37386c71d4e799cf239f270dce1b1c3139e673c8e7a9c37386c65d4e799cf224b473b88f31ce939ce7398e6f11953eee7dd9056a347428440151a1853a1fe488582991bc6063c1ba8fa8a33f0fd41fb8e3901353a9e64c8ea7192a324c6488ea5193a221c64d4ff19fe2454a847d08f0fe9392e3a98e4aa21b0fd4886519d85e21fda845c1e52115427e260909ea15f1d6c857509d87ea42728cdcfcd0ff93e9e7ef8fa69ef73dec3fe4f0f9e1e1ff2784cf090ff9391e6fe8e46a0cb41943fa5067a0ce1fd27d2cfa510193d567aa8e609e0b3c1440751999c0a0c528cbc1e30ff546560ee87faa32706fc3fc5191875a203a8c7c5c70ff5463630487fc9be737cc299518b8c0e1ff28c4c5bf0ff5461e2e087faa30b1f54407518389121fd28c0c01d0fe545fe2e287faa2fb16343fc517b8b2e) (ReplayFast.packedGroup 6 0x3e497c87850f5e0a94961c7f521464b0c68e91831a32379c2af814b23114be63e192390ff2167497c53099fea1a0c7678805204e0d54179804f1a623e5407c8de6a5f31fd489691711b32423c6d592f91c5e3afa89fc80722324c1471788050d0644b48b89089a282450c6aa8dad1f394bc677387fd045608943fa80dd25e248ce2228f9b228238bc9198167199242243c292c3054a44b4767906da04e0d541799294a587059c8518d1d05e634646f387fb1a624bec7678354a1133d8491c92a8a5e33b9c3fe822b044a1fd406e92f1054a0254896916d1d9e0d541bb82f31f363b4440783331e5242247ff4ed1900e1a0c4028ed10dca1fec838878324854bc677387f5100e1ff47cd92f1100a4c1c40782090ff611cc2348f9d225a3b3c1aa82f31e5203dc0b1844521254c1e3fe8ee70fea4bc440293051f360fbc98392c30ff641b41d390a2a5871fd497888051da241f4961913f22823da49194ed1900e22ac767916d1da2409c3728d19249e424a836d06d1dce1e4c9218dc125f63b3c851835505e647dc80c53079dce1fd49788805088a06bc8498162a5e33e6c403868322e236646d692f0a27f201c896907d1f3a44fc1768e2f1a314c160279118a6071fd4206844522814c0640682f910054bfe78088049db34aa476c4d2f8ff234bc8348de7031a3ea2922c7f905960b2492252fd8b3a151476c4f2b8ffa0f3479552278ff60664913523f85de0bd491f8d18a5f744b46cc8d8f20e14be67918f3f1b1e15c2978c7f5081e4bc297ad2f50fed4bde62d91f718b135ae88382071ad54bd626092a0a5e72f447678bcea5e3493c8a052ef85f2200a8fbd1f71c7d4bb6952880ca5d71e0495052e9828a40b291acf9324694b9e5b6886b16d54b965ab824f16b1486677583ef2432026a971c20722994b8625d8578a58b46d44d189a108ee4b1296fc9a308ea268296eca2124da287a96dca531d62294296cd107101e41b480c90a2a5af304c60a92d585960b246f14d6ba12235ac7c88dcf1bd14b4e4b7807f12e14b263fb928d25914b4668c831d1bce04fc07c816ca58b262473a92c512dd4b3e5cd887117314b3676d9170a5971fdc7b4913d0e760fbc2ce9144a593131c8a252c78fe6013c0b152c5931239d48da897113423c6c71b52c3886a111c95d52c1900a104c92452bf96ae186c5ac52bd8e6a18648ac52bb900e3b6c7ce916ea5732e6c5cc825f04aa204295bc2f11bcd4a2e01c928aa56b22842b94dc79fb2371c77b5081a1021fda959c7fd01aa4a9440652b18e621cdc6f452af9442392450f52ad8ff61dac7c392110a9a45fa955c20d0ff14aa62ce87f8a54f0f3c40951cf8ff6153c8e752a58ffa0f340bf914ea5473b5c3fc52a18fee16747d98ed7253f22448a450818b3a420294ed1070f854a6e8768bd51c163a545b08ba516e62e2271bc4591c6d4a6666f8810a52f1fdc89c889d228d346e68d92959a62379a949cf9710a20332948ccf9106644da947c7f72292451c39b8ed6a51b0fbc775880325170a7c04d528985760b046f152878f321e3c91b52858412203a848cd6b21214a0e3fe817f079a453a940ce2f228149fe88580a2a4fb36a43708b9b182646ca93dcb9b04ba2e6293cd10b014149de4b7845912e149d68858f40a4d72afc9355273a1e643b2934c47724d149c63c987c2a49320143419248a4df012c88c526d9c9238148fc526ba1e643b470552699f9e11ac933cdfd1bc9499630b9108a4c7011c0248810a4c3304c3788c14a4bf02046f1525ba4b6450a92ec7f51c7201b48a0840d0fe5496e28b9188a4b33b6c77b51558ffa4554432914c9ca31ff406a8e5110ca455292bc7530ec237a292ad06d101d40f622d903d1bc5492e275924aa2fb372c8be52538f1e3bda928cb9b04b62e62927c435088e3792926c7fb20e237942aa918e9dbb36b476e524b89d237a2924c6132229491e7cd91430fe638bc72052459bc6442c0c78fa8a4871e4c3e152419ba237a2834c07b00f241a4885523f863a379a91ec7590eba20140b1804f212648ee22287f2a473441c3e15237901e48d610487faa46738bc2078f95100948c61e1880ea14b01948528570a45f028441580a2a45b357c8c1522b88ee11ac6f24f018fe600cc122804f1e0148a63fd8193244f04fc816513d8e9e1d5c76b513f8fe61fd421a913f1aba44f2912ce132175487e90f87fc9d7303dc0848eb8a4472d5c1238b58a443294c0a38a50a43f05fc1e19152a43b1e643a887c4a437151c25d8576a43301b43f9502189b2408290bcda52081485626c84dd1ef93f2e72c8fcb0ff5484e10c8fcaa423143c2868de8a41f09f47c2520d900e3b6c8b64ecb9d96200a905c80f1fb646427d3cfad1f4e3f6c4075209846e3aa2903c8ef007623c2902caa320762a92901cc5b1c7e3162900cb9b173247c43238812a3ff288408b8a1ea3fb03f408180ff0ae210fc3f951fb8ff604fc0cc91969db71b9476d51f99e1a3f128fbcdf91f0147d60468fa8a3e7268c05689a0a3e32e6c3278b989a4b3ea46928f20a3df374c76b4edd9ab23b728f6c7f320de223489e51eb9dae452a8f4cdd12249479e6688eeca38b38bc8e251e585da379a8f1c80307da184c8905051888241428f0c2ed05e6379a8efc7f70e763b1a8eece2f00a6012c80d86131009476e3b187c6a3b3)) (q (ReplayFast.packedGroup 6 0x288270fd2bf1c3e26f44dd8e2d1d014b3e5d792cf176135465fb8d51100646ec5fc4d5197ee42845fc4cdb98a63b9c6284e2b9c56481e5068f69141d4afe47892bf1006481c3fb83f711dd4afe478803d11dd38a65188e289d0346d47405223a4464afc4014d3f853a0d7c87f52dba4424b6c3fd4d238ba218328f2c18f23c934be69790691a463d5a985c17f261541465ab824b16b1370676b926d1cad479603a8fa89b27172c3064cc18136028c6778cc11bc5413e827880ea36f1a3495d4e7f9cfe34e48db51d5997a3ea2937c7f3048a44aa76fce4922a14c2e9858edf24de47528a4c807095244b2937c75d03f2453c12181f90eb61d5c6f9926f0fee1fcc2d483eb0a8245228ead1d51dbe4c2c0fc880d229e090c17d92550fee16a429b860d0952201a8eacedf03f24754121529581ee409e813929506a93ffe1aa83331ffd4756194926f0fe63b7c98581f9100e4754407880d254a12a46c9912d203e0be4179880323ca3b3c402835500a63ca407b81629b271b2417c88029d9b21b41aa51d5900e0ca476f930b03f2203495284a923aa36fc76651d58652475440384a924aa49bc3f981f91b261fe46e0916d1ee21b9437786dd0dd6414469f87f306520fac23184512022336c30690a71aa214d480d906f1a86204a66dc61705f2200a6e0cdbf100d364e40384a924aa1fcc0fc8207220e18343e18dbf22da1b9437786dd0dd641446c98d3f85f61fda6c9c7f307d614fc29a8561214e45fc79284631a963b744098d931a7e41ba6dfc6c905f2200a8eac5a905f61fda766cecd05f2200a987c9a308f2268276fc3cd101942a68c38d5f22fd35866ae8d611e494796401868323c547be76d8dc71bd14a8e5e8868b179d4c363fd8ef522fd4c2e98582fb101937ce07e90ae9a43348472b527f8fee45448a38ed71dd649fc3fc530b83f2203498583cd04861fdc6f9930d25a2407c3fb853709824542968c7610ea64b44951530d8b461fda985c80d0fee37cc03381f926160cc493787f3251a4c348f78541214e407c8a351498e9e42bc7b49148a3df4c2c8f78e01066220341ac83c903f23ad43af8f5b02ce201407b82c5073e34d48f251efa03e07e403387f7101a4c2c84f8df306620f24121930d24de1fcc94683592592451c8f785ff054a0a7c4018ecd900e0d648968ecf1d9a1a0c1cf880505e634b407b90a8a3df1ecc92a880d0792028485191ef036e08243fc8edf1dad47be05090a3036e40648f787f8a61b168c3fb530b901a1fdc6f9806703f24c2c9868243261e15043ae87570e9e42bc9378f690fe64a348a4d28f229247543fc530f83f24c34121880d0fee019c194926f0fe64a349878e011b7e37046e18eb50ebe1f0c0b18167100a03dc66d93110f26203c1098f2906aa09d413b827b04fa0bb48908de7054a05240508cb301354c4640687fb028a0bb46f3530fa03e0ca493787f303f24c2c9868243101a1fdc033930f0ff24b2476b8e050ea22014029816301ee04241768de6a61f495410391070f8615848bf8dd91ad64b22986c3cd10194c2e3fb85a31be53e461628804a5a349543a98d6aa3ab49543a78d6a9dbf1ecc6ec8751230e20141628edea4ab3f6c92a4ed19bb23b5a6f9c1f9254a203289fd22f0146200c775868d22414b0e1f79120a613091c40152d9857a0b0c8854edf80a64a4a6cbd01f228d3f5e1628fd6a55b201c33f86eb22dd4bc66d18f3ca5674acc17d880ca56f0bdc95b5301863a05140b352ed85ee0bc475e52b3a5662034976930125e24ab26a9cd531b2e4832956c7fd01ba48f43fb8f2b0f8236ac3de87830f02440494387f91dae1674956880f04123f6c3fd8edf1b463dda956cdab0f961f3476f52f9827e03dc0b6523d900e45c4455916ca53f1fdc94f9150a597203c1b3818d209d4bee31a91389ca71d843a98e531eea13542719256a5e3203497892b325da4c0497d8f2aa5530d1475952fb8ec21d4c3fe880701ba1fdc97d88ab22da4aa428e92f50ff208341039239101e1fec3c186dd0dca3dda954d16d0fea45048a19233089636b476e920d1e46203c6d1820d25523cf297dc7610ea61fd484785170a3a4bd43fc8207220e083c91c87fb25f6461a919d1411aaa450a978d30125664bb440692f11e554c1e2b9889b0ae94bc63fa87fd100e03743fb822504564bc498392330d1a1d5c3ae874f259648f489687f31ed20a947fa92f925421e143d787f9041a081c107880f255a4b62919c8071dce48cc3f98ff5261244b497c908f054a1e143d78e2f02c60bcc66492c2a46748cc3fa53078ffa089406e93070eba4b2c89f87f2a60f4bc43fe822b044a1fd440380db01a203743fb8ee7227e1fcc7cd930711563b3c33f868f22da0bcc6b28df31da2203a6f9c35519ba08247ed820d06760ccc19f8f290ff61fe47ff8143028248542368df323a94c1e3fa88070ffa3b9c89f87f31f3644b46cc82a50d8641c49839236a5e31ff411582250fea201c06e87f725e21a343ac875d0eee44b440282a525961fcc7fa913f009e4be40b187850f5e042c07c90a3216634749688f911bce1fec3fc814b25f615148c452cb900e1fd4346912d0d861d644028d9922e21d747cd8dad20e2493c3fd9093040e058c96587f8a5e31ff41158225100e037477392f10fe63fd489f9309225a423c71781630216) (ReplayFast.packedGroup 6 0x203417c8b83274617f45988763100a4b9455b92050ea61d849cc92af268a169c4c4859d0ff24b4c73a8e93268e28b452582fb146e2914532939314be3a745598ac71e7246945688f4521b2438487390df16ca46b4675880325e60bcc44d8c7d0ece1ed41e68ea50f72322c3d58bb118c24dc48ab87f51376036c06e80d125be3a1c4038c2113ce389474887e31d0a4d2440790311cf228a479b90bb1e16290c8748e131d323a6c5588aad15862afc7a790f321a243b485f8e0b16c62d84738833d1e520e8c6098cdb17324ae4834811b1e6539c640387f50ff246441aa8d0104fa442c7d685731ce2496a675c75b101a0be440192f317060bec51b82ed05e64e8c9cc859d0ff2169c9698ad11312226c55b8c7d0bfa2cc43b187530ec21ed41e68ea50f72322c3d592af176220146308dfb053a201c9c287e3101e40c479b8367041a43fc85d8e1319d64ec413e834f04f60d0c9b8915322ae308475991910fea389c06893b300f602249da93a11cae3f2c0e6857324b61fec738c437090211cc73853a1a6064b949d093b70ff60e1c6f38cc727394ede90293451cea3a4c9a38a2d1496291453289bb1d0e3a449a48a291482298474e8ab3158e3ce48d28f4521b2438487390df16ca46b43fa939325be296c7128e9b1d0a2abc73c8ac31e163d3c74c90d1155a42fc55f8b6321e643b47058b6119b6305437486e11eed4ed657c81cf15ed4ece3b18805101a0f349d193990b4e0a74403859d0ff21f8c407820d0f6a17f49d8834f22ae389c9b887f506ce0d0c8c88eb322a609f487f8ceb05f2200c17d889b013e3ccc7d68fa91dd615cc0e68e4b086e1fec28e8f491ce33e7473853b1a7464e642ce87f9101a169c14e875b0ec61d9c1e688070fc6203c87f8ce919d6339c10685fd19724ec41aa937122ae0cec19e80db1c4e034482393031022027c01587f2a7631d9c3b193a3273216743fc880d0b4e0a741e688070fc6203c87f8ce719d232e48978ceb041a0d9c17d889b031205dc0c3834523223384823809f1e663bac7254cf79a02464267dccfb19ee3e7a9d1d01f27454ebe3f78806a75b06248ab53ab8c0603748a653a38ea61d849cc87b5101a0f3440387e3101e4e8c76b8e490ff23ccc1b3820d1cae4e9c69f910b05e64ea60c6880f06ce4b2c6808f1ca74f13047e58576a74b093c3f953a3901a0bec9cc84c10a4245429d0d27b25724e7e08c8de6a727294c2858a509cef2f5c8658e7727254e5e9cb8b6ca73b334c7aa51659b5a37946d18da122c94e6e8a5889922894e663fb82fb10194e5e3168b6aa72b49542f89156a447063472b52e5a5ca488c3f95393984e39ea9c7d38f100d4e462519156a49728849258a1ea4b3203c3c99258a13700c484d538fa25a4e247139156a71b07a49b5538b9db6203a9c4c807094644b2902caa3154a48142a887faa70f151c2bb538593ce389c4f253838a9a15da83cc7f922f6229c8bb5103901e08348814dc79b8e41e47ec535d8d064d729c0c20d26ff1f8c4074fe189b213747f08ed6a6fb07ec853537b98c23cdc70953798e721e048ac537796da18a45b553758ff215148bd5373a3f2287a9b8d15310a6455a9b7c0f9027e05ba9b6c7c10f7a4a1c3c0933ca6d7081c121536980961fcc26391dca6cf1fec2a28eb6a6cb3b5c8a2536383d21fea9b0d33506b21ef29afc68d100d4d761908804a6b3172c2e89358a6b743fc4075359901e43fc3fc53578ff64d562e585d126a71fe49a8c367101d40a618d9028a69f10ec3fa534d85da0bcc6f38f29062e0d529a5c04f0fe53a3e7ca8167199241b294ac16702124a52776cccf1dd932de7a487f5249e4502659ccb322dd43d60198feea3673f6c106918c9aa314dc17d87f6a58b1e4c77b534182da4d040b152bfa57e4b1266dccdb1aa246ca93ecd5119b649f2866cd512199481e90392bf21e93d3690392bf1e993d0e95f92071e85430e90392bf21853a2e7458cb6a1833a2c8604f399d163ce2712d2bf1c4939d695f8e74a02f4afc80b50b9a57e42e273fd2bf1cfd3a369038e8c9c434afc7104e1f9c3e3a3a8dad2bf236938666a88e18a19f481c95f90cea197354486550c599b6431273cd2071cf139ee66d8e7aa0bb336c82e51b19aa246c273bcd511ced417e6a8905e9c134afc9038e08a18f4afc90390c6a693481c50b5347a40e2862715ce2b14654d167158a30a6870d441a58ebea68334ac99fccd51bcd4cf692a8ed71ad61fe299dc32500a6059c7ca80f720d94ce62ce85451eb94cde2ac85b70f854b063fa8feb252220143b192c09e273c4c403533586c22032775ceeb00761fda76acfdb101e17642e887f91daa1fea999cedb1bca1e8477b52c39006184c96153319dd600c48a54f93a4aa3e4c8bd8f251b4e41c2997c43d0b3e15d2996c7f520e2460a995c7fd0b46466a994c1f900ce44da993c8070d0645ca992c5070a06204a991c04d058a3e5a990c37d057a0e7a776cd311dd94c7e22284c70af54c763fd91871146462298dce2f082a058a98cccdf22b94c5e96087f2a39704ec8e55315901e46448b08d1d26270dec6f34cb39b5245aa988c0f30202379a6a1c60f2211416e967905a9d0333246f34e2d8f361f02714d1831c633b748b64d6d832a35b43fd4e939c3e3a4c7478e311d0d3a2e7158e8b147228dc7148a1f10b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d643f587c1101a3eec6d583bf1bca1ba46d18da522ba45841b38fdb0ff2167479e91169e3307f410287fd0fe237443f980ff0fee3b062a08ff78b463aa26e8c445271f103c8a04f158fee03fc3f94d2f886e15e42a78d5f0ff607c47c5504ba5ca412c40252cb893210f48a04d33a0e2450a6f6c4a3225933fe3468831215e42c2931d26302d1475e3fe84a9275b1ff42e5918ca753417c61453299f761f0a65bc80f1fb63aba728ceff10094e9e0278168a2bf203c757888522bd33be04d8cef01453b868bc8ee122f533861b38eb2a7374e6c3fb4cf799ee1fd2979cd511019339e5c192e71e953a8e5d28ea319ce4bca65cd163115244928eaccc323a94bce9bd92f317aa39da897c7630f8141d66aa90749c6b029c71a52a99d4639dc5ea8ce79d2a3a849678b9ea01b1fd4100900c99ef44d44278f96a76f1fec3c9917e9c4f0bec4064fd3997a378a9c2c2f91019392e17c880c9b4f29045218a3723fe39e28bcd1791b4e45ea69ed1211a7a456a6e0c7f509464502682c7f51f2e33e41618feaa20733ac9854df9900e10dc251920c9dcb1fe43ad83cd19d64e643b188050ece1d843a9880f041a0d9c77281890a6e147417c915726e2200c06e87f5211e45047499233247a09f422582f306aa407c19f8f291bf2495c8b28e4922063d02772c75b079a1fe440783671dca4e6468287630ea61d843b38ceb1b820be440192f31706168c5988c7d25a626242608ab7041a40e48188ad1255e20149728bb105f60bcc1768a3722063d5c7d48fad1c9633441fb904f19a6379c78e8fbb24f60e1c1bd87fb15ee322c4038c2121764e149bd8fd3053a0a646f1910d01aa389c3e18783276d3f4e87f809f0f0a3f4a881c3cd101e0d9c17c8803041a440c3c28cf722163f04674880719ce4aa40bb8187068a0d3c8c8912f1972338482352a9901e0d9c10683cd22ae389c06d87c3247a3eec7cf8eb3059a0cf41a18cb9208d33de3c283cd101e0d9c17c8803041a201c67b915722a6389c1cc87c3247a3eec1648f9e99ef0d1467b92a8a207203c1b3820d079a428c045829d22ae442c1a28cf72205370626087f9101e0d9c10683cd100a407c17d82f905e6451c8a8880307ee0fbc7248dc10fe64e9c7a08fcb1ede1e14851829d2216334c66c8ccb1ea93b969cc84c10ff2203c10683cd0b4e3b249cc81890a6e14748ab93711dca1fd421e914099a73c74680904e9a0b1fe44078d3f1a0a1fe44078367041a4e643b0875319a6442c7ab8fa91c92063c0c58de30ff637f43fc820d079a0bec17c880307de407c2619145227217ec0c4851d1ca2455c06e8cb699a71fe44078367041a1d4c3b0939919d63414669924509860f3467d8d011a063acc99482f305f63ca49d48dc11bf24eb417c8802a75b201c1f7923d221e44e406e84a32759334e26187f9101e0d9c10683cd1f3e3eec66991d71ffa0bcc17d8f1d275237046fc8fa921460a7c04580870126200c946910f2289334e3fc880f06ce442c7d4818d05e63c728ebc3cd0ff23e7c7dd880f06fa475a994c7f501aa4ca28ebc5670f8534163fc880f06ce08341e68763100a1fcc179806d1a0a464478e8f9f067a0cec0c680fb23ae34fc72b807900f6442c6698ccf19fe341c7aa802f102201146f64d058fe634140368763100a0bcc3fc880f06ce08341e68d3325963acc8278e571f520cf419d80fb0236334c66780791eaa00bc4088045230209348858d2f1a0637b2699c06d25de1fe41b3820d19d6340469f910b248a3ea40c78de30532028406e923c9a0b1fcc68287f9101e08343b1880505e60bec1b383cd19d64e643b08753203e0be4176880307ea4e6c7248dc11e82063c0c693a903164b2c78e8f291bce1fec6798d331bc637ec40386c91e2a09f41a79125271e37443fa8de926e214dc6b44f1599e64e643b188050ece1d4c3ad8f151fee148c76092891e32373c6e887f520e211547234d058b4e4e62865d1af174e38ec5eb8ba31d2a2f548658b9f21ee2f4c86690c51842309a67fccff1a0a3e7a7e7c9a313424b7c7e787faa7470bb46f34f1b93463c6c4d04ceb99d607dc9d14e159c2a309482e8c5ca74720349d185fd276a3caa882c7f31976005485b534592de01dc4b853ab9d224d22728c1f91ca13a4e06a80dd22854ed69d193b5101e08349cc859d0ff1466612b838523314ed63f1880699d74e8c9cc859d0ff233ac106880f0fc6201a675c80d27464e642ce87f919d60d9c40787e3100d33ae675880d05da0bcc9d193990b3a1fe42fe87630ece0f349da87fb1d2607a49d5934522ae037440393030fc61fcc759904f1f3e0d0c0cc910522163ea29d5c7f9039a3ea48858389101e1f8c4034e938ff2454c1a288070fc6203c7598389070e442c7498de6a76b33ac3ad880d05f2200c9798b8305f628dc17682f327464e642ce87f90b4e4b4c568898911362adc63e85fd16621d8c3a987610f6a0f3475287b919164abc40292e517624ed48a993ab229a0d144f380d5100e30843fa87e3101e40c47599191217634049bd910b1f5a3ea47ab857303ae33442258af71bce49ec9db53b599d6203417993a3273216743fc85fd0ec61d9c1e693b5268a4dc48ab80dd100e4c0c3f187f31f3e3acc8278343220a442c749cfa919a23d5a9a2c3cd068a3acc3f18806a76b4ed40e7817f0eb6) (ReplayFast.packedGroup 6 0x428a738cef91ce13cce6f0901ca0d33be498d840f020e1fca8e3c37d0706471a95ccd1f19a2379a738cf51020e058a855d003215535d619788049fa71fd47cb8cf920ce0b0c7e94f11814633bc7e94fd59faa3c426a0c0311dd6451a989d19122c20dc49894e2b9c56292a9a3ce2b1491387e70f93469c6f25bc4b892d31c6e1fe293ec6e30dce204a9dac0d70fea129406e87fc9bf3112c6fc5333a666203a6b5d2551ad54b4696893989b53120c3fa4ce199c2203a6e8cdd10fe94b2e96587f49a5f0bcc406503787823c1a991d3230fe948661fa9218a4bb019c92e528d87d64a327ebc2051fad34f6177880ca427160c909537989924de29b8d3710ff94a4694887f4a38b3da48e25231a07640b299bc7fb04120dfc81653958d060be4401516b9ed221640ab916b08964e5499b88071f5e128c25387fd0f06079c2b987fb11421fe491887e3101e20341068d3ca4631ff494e92432462455a7b6c7590f794cde9ca880522d6201c2258f69266e1ff42d285a30fee03fc3f98f6d1ba2187405f80c101361e0c3629108a66f21642258f6903fa07ec0f38f8b22821fec3c18573266e16dc3f587e30f7e203c332903722121b0c4015395a2d621642258f690f0615c28b5c8591ed220148b58437272a34bc2bc854f0ff6079c3fe84a3100d4e569ca88069e2b1e4c7925395a72a1fec0f381f10ffa128c2d18dd11e294e566c68d8b0a9e11a440693951eee36a40fd87f30ffa03fc2d187f6a72b055c25184a70ffa07ec0f383cd1a7a3cb49ca840f1e4a1fcc88380ff0ff216743fb516b90b2055c7b4880522d6201c25184a71f5e1ff40f387fb276a1fdc93e859d101a1fe41e68d3d041a441c9ca880f0fc649c42ac8e4b1e4a200c23991ef8d064aea93ec4a7094649f44068d3d8ffa0f348ab527d8ff6128c3fe925524fa34f42b885790f0215142a687f9041a441c880880f0ea247ba69ec7fb08fa34f42a2855f24721fe269ed2550ff615dc7928781220e1e643cd933d1dc149f625187fd0fc6203c10687f90a8a3bcc2bc87a908fa3d929dac2fb1019339e5c48b8b19ce2e1294dc5d1196d3db677580391eda200a6d3c36720b94d2682e81bd1f5545ae8b588069d2346d47438e9126921fe456892d31e9e38948688e85217e3a346d38b6314b62ddc74b8b8d155a2ea455f8e3b21e64a6c73b52738eb21f843e04d9ba246366c89052fda5fa1fe282ec78521453a2e1f4914499c3085c67052a38ffa1f949954e478fe611141f78f6c9e334584433915ca2d745ac42c8ab7240a057c535815114a2279c70f93471c563c6451b8a4914c6438c5598ac70fee391c60a880525463a2c8d28f69175e1fbc3f587e30ffa2cc44068c7d101e07f40fd81e7078240dc64589bb1ba21fec57b8ea510062e0c3f992df20c240c4825868326f2042c07c91b521c242ec743937b05da3a446f393491c0a28bc9578a451452297c52090c914b62abc74b8ac3155a436c55f90e721ba437c8688b65217e46b45b1905d08e61e6c7a491690cb2192c3df8b990f0a30848b98cdb21422d8487f8e0b159e49ca82ecf9d264d45ae723916b247a200a7edc3871bcd45ae17c880c9e33391c40280ff0fe637446d481f103f61fec3fe84730fde0bfc40186831f3a1c2a723c8051db6203c72388031e3237948b582ff0fed45ae407916b206e1ff43f78859206e1ff42d1815702ba445c7ed87f3206a3b341df880c9fb737446d48f5d03e216ac3fd503782ae05741e181fb1d9a374481b516b8d121fac6cc4ec19d821ff278ccf191b5a36ac6d487f322d61d643f587c0a2d7055c0ae916b1fb536a6222840f091945ae1df880c9e33055c0ae82051e3237443f983bb1fb740d47664e479dfa3b6c40788051c8e0eec0fe82050ffa37443f9810b01fe03e481a87f70b464c547ed87ef2319391e40286831c8e1fcc309840f1ba245ac0fd8da90ffa37943f78d989c8f322c76d880f203e2014341904b1dfa304c95189e71c3e4d1c7158859240a2adc0af8a6b02a2294474591a502ae05747b48baf021603fc07c90350fee28dc5248a6321c62acc5638e4720ba1fbc37a87fd1662203463e8c21078607ec0f38ea51d9a26ec3fd8af720622e0c17692df20c242ec6f391b521c24dec7028e871d224d245178a4514be43245578ac321b6439c86f8b65235a4ed46f29071265a36ac36d86df1e92101c205937924fa204c1f48d3d224a19946a087bf0ac645129bcc75f0c224de293ecdab15ee28dc3fb904b240a4abc5148a4114b63a5c5568abf21ba434485f8b6324fa2d8470590ed21e62b449508d7526394ed65c1904b1c3e4d1c7158a4914c6438c5598ac71d16469483090e1236a3a1c7489349145e291452f90c9155e2b0c86d90e721be2d948d68baf100a36946d0897116da456c8928b7b0c220fd45c892af131239f45148e2514823a1452d8e791d2e3c2c5569063157e43c486e90ed21ae383c7058b6316c23ef65bb8b73171a2e245d48ea2a0bb3b6c407905d077e203282ec6831dfa3b6c82e8d991bc941763fb880f1bfe36b46d586db0dbe1f043e187510ebe20341768de720ba42cc1ba836706ca1fe42ce92a11dae45141f483f307ea0fdc7de80bf1f16450c2af84071db235dc409505d901e4574782920b070e3c943fd85590a8a46cc3fc4efd8dc23bf2723cedb101e)) (q (ReplayFast.packedGroup 6 0x3ce679c92052349415e9028f3920ad514e9028aaca8a3412c5b0544fa7f62f4a715ce2b14c5387e70f8a2ea89b38ac532544ba40a2abaa24d2051565511e8258b62a88b412c5b25443a7f62f52a20d3fb17ad50fe70f8a2ca87b1e141ac8576a87721bc85154399ed215daa05c9a323e6502aa0ccdab283150de8b88d991b563792a1ad3551d761fea9f5cefd1d5d411682287f6a59b4b344034cdb9992332c81652cd8fce4b3273bd3fb16fa2de45c98ba71c7638f473b8cdb17aa3dbc9f5543386ce395a84cd0990fed50c64b7884b12e14dce9b98a20a68f2dcc5c492a9a7f64aa2860c4a30fe21832954cba52551385e70b87f8a02721e41db53f78bf24fda79cce2b1e72404c3fd90c1272629aa809ce2b24423ce2715ce1f1c5628b480987f9268e50be8ff8a36a027387c7158a2d268e4b968118a38a097412c40192e52026201279cca631e7150b677d92b6a85742848514fcd9f9a1ff2a14c16302ce332481354279ed24e9c027885f1d7d387e70f942593ce4ed44f2505189823bba809d01320a21fca997c545265d508e52f8a6114a6290428792af14515086767912c9ea3013c7a84ea3971a2dcc5d48b891c7a3a8a6facdf51025507e9bd90ba9e2b1fec2f28f14a83b3a8c85d541b8ea6505aa0ccda31bc9505e3cc87c0a0f712ec83d4e478fe6131c72354158ff615148388f24a827151c83c54119976005c85b540f98263bf460a540d864a4df29bfd37f100d502e23d87faa813488452d52e796fa2e445c98b8325ce2ddaa03cac31e9d4df60bf937ca80b376c3e05403900e1b2478952378f361e4491b4ec78fee1cec29d84c11d8d500607b810905da379a9ffcd3502d14af63c084cf257944ce8998d3702d14e9630d93a49c37386c3fa53fd9a22342c73790bb2406384a9fdcbd11d9e2f3a9fcd255220e3bda9fbd25522ad4fd60fe81e724e21fea9f9c68310054fc63128de8a5ff4bfc4014ecb85f20c9476552c5901e1794962529583ee3b3c0bf8325252a3d426bac40f1ae94fbe34688029bab1ef46ea87c2a7db1ff48c693ad0ba6395a9e7c4c708724f3a689cd1f02c6344c7cc53eb96e63a545c78ba29dbf3b7c3fb53e98fea01940ff8f96a7cf1ff43f2919aa5c74b8c3fe4f59a1423d6291ac20d24694f963f787bca7c7166c779526f86b220328e0d1c124dd4f860098de6a7bf3bf48b953dd8ffa05fc8de53db9c5e10547ad53d98ff23c844338f82a7af203c68893d586f6413a9e9c7fb0b9615148178ddf9bbe463a9e8c7f91cae3f948fc9150a4134ed477c9208a79f153c2bd53cd8c1a463477c8242a7971fe48858fa8a79348a482753c78062026a755c0d51d553b561148ef91daa39929e2c44500621fca9e1d3b5045a46329e0ce2f00a6013c3fa923b1b8134867768d20a73f047c9cf534f9c5e014c9a791409c0f2b4470f8a2d1c56291453290e315662b1c7a290e7218246948d390df1c0e2d948da8e87275628a45208a6121922abc5618f4f21a242fc5b18b7d235238947428e7921d23a5c5568abf21e643b47058b6116f22e4c73e8e90a77f1fbc3e04cb99972200a9dec4431a854eee2d787faa62f00c401c93169c3710548a05317a62e200a767cecf1c3540360298f9499e33ca48278cf122c1414e20390529ea305fc7ca4eb9a24e22448ad4d97832606c29dcc8070fd63fe67fc8806a67738bc99d51d98fde3aa28eec2fb0fed4cd677c81791d514cee0619140a7673aec0b652c9a32e34d47d0501ba05a341c8cb4f6f970a4b9c5c14fe19fc2220c40653a18f221f027f0cfe1276a4e843fe817f229d4e862b693b5274220147b78fe10ace15842b787812036201c3fa80530952019c9488f9705760b047888eeb259139c67258802a5934b2417d880ca03720349da8ef9229e17cc3fa88052036201c19280531ce212a4672816302ce1fcc3fb81ad01ee042494692911f2e407c17691451a32379c702814b1dae463c3fc80a71c9e4a2280dc80d276a3be46a8914e9fc33dbc10087f4a61b1fec6dd879926194b2680f914699cb05ec07e8f949edf20347b78807276a128c9524f6f83ee1ff42518806a0ff1fec3cd907ea7434e847b781f70ff93dbe7b78806a6a31e643c993511db13dbe9d084a304021fd29d0d3a1276a3dbc3fe817f229d3dbe7b788070ace15b42b7878127424ed440684a30952125c2558ce50ff24b2417c8802a593407c3fa80670fe61a0c30982fb0fee4b2494693691dae3f8480d929727663e5c3a8900708263be4132933a99cb201c4068f6f0fe64e8467288030d06184c99a90a110061a0c80f92c305f61fda99ad3350ace15b49da84a9101a128c3fa806719ca200c44b856f0ac2026c05090a31b4e407c77590b3036a203c89091dd23b21bdc9dc8d970f5e17cc77b4ce585f220329dcc7f5101a393c0338cf91f2e33f49dc82c319ca1f0472280a121463eec3fd8d1d036e06d48168eb91e054ee67f58de30ff6029c3c985d11e493dbe2b385610ada4cd42b788071ede4e849da93b91ea21ff40bf914e9ea34ed425184a91ea2403467c901f276333f46a093b119ca026a9dcd3b5101a3be48a78d51020e201c77c914f1ea2058c18f880d03620bb49a04d978fee48646cb539d99f207640b353a1910620329d9c7f7228e3be42a0914ea7633504788525b86ca428a676cced0532) (ReplayFast.packedGroup 6 0x3dca2a54af8f361f0aa56c2011df2041ca2c54aba0ca419c8af51e5a3ca1fe2a54c29924f1417e3c987c6a757201c3648ff89d0f3a1c9d5515ba2b622248924ea7a4a239da87bcee70f794dee96b8dfb281d432e8658b9f26f643dc85d944f1d4e40c48668c8d24c2417a82ac12527b138563ac93e49aaf3fcc4074d559aaa355c8c7505fa0be385482a54a7a1da2904a52d0f32947296ca378abea07b25bc4b880812079528602594a0a5d30e0497454a18fee03fc0188d131ca9527e9da80d5231952760fa8d049fcb0cb418e8fe49be708046f953b38aee16b43e1531185e20bdc98893b2a3731f3491e4e6d8bda39b48dc85eea0f31a349488cf9100a1d648585185901e3b6c8c24dd78ffa17642cd918ca4cf201c76d923c9d6f15346e353a1879a2032893c763277d46164078fd9230a1e443c48de49967184c65991271b4237926dfcedb24795246407838919c1526614c829d1fd540f64b7897124ee4d1481e53d7a5ae37dca074d0b9a164f5a799cf330a51503602594889c0f443c7035323833a3ea2a4bcf3b280643ba744d3ab1d0e3a244de949ba5be3892855d3c72156026aa2dce95288539e67428e789c172034705843f0fe6516c21e8e392936525c40280d52645525ea4b880f1c7210f4a2d8805087e1fcc0268e0b29365034a4c80d51f2d526671c843d28b6201421f87f3009a52642218433292233e49da8dbea923516c40282c1293252447059255088610cc9d087fb0f2649c42af8f251d6e499a9d0d45b100a0b042198443100e3b6ca4c8e0b2922225410380ad1fd637f46f293a10f2245a43e18dd70abe1e0499e907908ba117c6a9540d85f61fdaa4dc1fb1c15525e705843f0fe6516c402804d087a38e4a4b949b01aa3e5aa4dd4971c16516c40282c50582526ca0680d51c16524410487fb041a1fe42a2949924aa516c4028895087a110c2198e3925223adc6f28ee11bfa4db471a930b1eca1ebc2bb549b85f61fdaa4bc1fb1c15499e9338e34a933382ca4c80d5292e0f340bf914ea93307ec70554978fde201a705ce0b29221ff47ef8895231a12a44034e0b8ffa1fbc4034f1f849a3c7aa0cc7c3283245b2918d2310ff53ee63cc8fb8a92352440fd83cd02fe03541214dbf900e36fc9064e678f221f0a8e0c7fd0fe23b02691c4a91a45524644a94911df2476440351d7a21e452aa49d0d7217d47668ec87fca92b52543fe5491a9221ff421f87f328b620140268895088610cc71c949323ae1fb440384a91d821fdc07f91c110061a343648e66a327294c0a18a50a267201418e9132a3af1ff43f98805009a0c9440391d709521fbc9f3918d101e4d541df82f323260d548c88efd1c15464e19287f3206a3ca40b48cd7199e33547308091232552563f28f26a92722547d187fca9231ff421f87f328b6201402688950ff6201c25487ef1d523be4a4881f1260252248f054918ffa201c25487ef1aa23aa2705c8071d9e09dc76186c910053a5e79c91b51d0e4eac70f8a45289a438ca248ac720c243845be91a91c4a3a147468a411cf243a474b9453157e43cc8768e0b28a22de473b8b9317362e64a4182551e7652148778f4320c54e1e7858e0b20c651448778b791e764e1a9efcecf27bd380670091f89a471fa4691548f858e0eda935d26b28a152367679172a4b3203c3f19258a32b465466a8fa0a9173be4754548981f204fc80754879c1651445bc9482a70f2e4ca414ec59bd23b149c354858fe642dc65d800d00222042a41ce0d171e339ca40cba929015046a0887f2a8ff200c9738c611e6e384c5bc8e771d4651faa40ce3d255138566138e14a817502c6f2547fa39a3792a3ece011bcd51ee87b944e9b9f41046e79374a8f31e44897541fa83e40c2a3bd0d1217f42fca2351d78ffa1fbc8eb547594a64844528534790062e0c8249346a8e71b24341870aa3b312a48ec4ea390062e0c9bb8ea2a8e3268c71a89a0a68f2e349a35465a17e2afca2390f316fa43b48d48e0b28c932d63fb8cb50fe551be74b9452a8db4344876946ba17e382ca239464a3871fec2e591c2a70712ec9c14d078fca1e4c3e14d039a06341c65b5469a09e0d8c6f354679c1651429b8cd3523c132d60168cb49f470bec6a88fa2996b395465a8e60a84b3aeca2a80f9201d515675d8de70632059aa2dc461100e516c3f1880f0fde1ff4406843308862254a2a82f910061b24341942502fe4dc2a32d4511ced3d8e88382091ec5518ea0589a0a8c343a474b9453157e43cc86b90bf288e39dca288e0b28bf43b48758af721de4884a01cf0b20c5516e406945b0ffa07eca015283973639daa01d45b28064ed49415403a8060be4401545d9dae3b82a2dc8070952500c17c8802a8b3012c0b15457901a0f343fe5455910620328d2c79b0f7d381e76b8500a09738d48c75425a84a45cc902c20d0ff236b49025425900e3794a1286c122e5509610687f91bca404497852059b563d929fdd3fb240a50948258e0699cf412c67353aba84a4eaa748d205284a412c9fd8e90a1974fec8655207a40a509482592069e9b4814a128f4c9e8750947a150c3a84a430a710d4251c413a16a128e84a1a7412c8694f4ba0963d2a70cd3fb1c31433e9029425219d38368258e0ca3634fec8d84e09a40a509470450e1a0964382863d425240a431a831d20520c5))) (q (q (ReplayFast.packedGroup 6 0x3bbc0fc90caa22b1fb49da88531d82203417d87f6a75742bc9d58802a6871e6c817535fa15e200c9d5c7ed100e12a49d551df8fda1fdc2a08ec126fa477a857c80d05f2203440190af00ca1fcc17d94daa3d3344c72a4f599f3a201a857d01f100642bc7ac91e90b4615049af94db0fe6012c9a18d4101354d7e17d880ca3d31fdc17d880ca15f203417c90af00ca1fcc40194db05f620328add15b10054fc69f88de4a9b71fdc2d184c707de5382857c803215e1fdca6d91e926bd536e401873b00a6012c40294db0fe54d7ea7b8f96a3d3200c85791e926be445440190af23d21fdc39d935f1bb6201496187f3276253dc67c53b18a82168c9a193b09bb7376c3c087ed0fee1504401873b26be1dfc2d19291058a501493f4ddb8fda1fdc2a088030e764d7c3bf85a30f7a1f1c40394f7057a0b0c1628ddb20f23c444028eeb26f232e46b48dc91bd147a63fb85411006168c3ac874f0eae2014029929124fe53dc7cb527f90061fdc39d935f05760b0493f8f1109763bac6f491e9229542be85794e700a6538c40354e7a9ce53dc7cb54e7a15e4d7ca7391159c5e014c025911520062012a73c80d29ce1e14676878326be42bc0bd87ed21560a7440394f722de41e4a5e8cfd1c6a1fec7888de31dd6023c6fb8cc31db6203c7c687b1073640bc82a81629f1b1e0c3f68e2d1bca368480f8f8ca1574d7c050901f215620149448cbd2521539e9af90af02f61fb43de87c729ce201ca7b82bd05860b14676907921623c446f18feb29da40ac0928cbd0ff63da407e93e329f142be0bd90af0eb22014029929129f653dc7cb54fb99fa0b040978f10a9f31e4c9ec880ea9ef1fb4403868d27114a463f6929126be4e22a7ad355253553ce67c93b11f2d53c681d87faa43b08140f8921d0ff553be10b880ea9db1ef4403839b29c6058aa75c88f0ae953a62a28574a9cf0e5c3de54e58fee090c84e933d2289538e02587f31c5e4922689c1291a2553863fb873b2131537e68e90a2a44b489473751f190064b9c73e8b8316f239dc5c691f117524d1aa6ec5a12195535e68694d6a9b71a149615461a1be5182a6cd2c310093a969aa880ca83f507c7524e959d2a3a929fed3fd1d4940c68188ea49cdf39bc75254d786323af2a0bc751282d40e60a9814d204d51f6a3e92109d4b3a94a2b9038a9ab297ca2654d39452387a92dc29924b54e8e9d1880ca61b1e643df4d218f361efa750d0591d41497e8dd8d7ea0573e5c67c82bd058640aa676cced10194d164b78971268a497a67ac7fd09464632679ccf319ea32da8a6cea90c1a49548f5544b9d9e3dc2693cf13100934a66948d271d65339e1a9834d1f9138367068ce6a32f02a489a541fa83e203a71dc3671c753a063bd92949d3f1a3494a505b946e1fdc52d90e9299a4dcc73c5203a406379c85c8e129c7f03dc0848e3ea5634ac43fb54659586296c8738f4f28de437c86894649c33444440151eb81aa090a958d2b123d54b263fc92c91cad3a867508e19184e4334a3d905b1d3d4b263fd836d06d63fac9648e81232d468e7898802a15b201415d80cc9aff3b3c8964eb9a21e3ae489d8d7f215946ee8dd91a2a8934b54a23cdf71df94616a0b8de89c7f38fc7949184a88b3b9c9df514990061a0c9614e9d9d3a3b3c8a44e9d80a60c94a14544f9d76403a73dcde325ae3a9a862ccd31bc546c67ac93f30df24b0a9d4d3a92362431270cce191cf53a7e74f944e9c5738ac74e544da89a3a72871ce2b21c5510ea2690e29c3f387c523543fa87e291aa28ce1f14893a36a1f8a449c4338847464e859d0a3a32867d0cf28a1439687294509d433a84a214e119c225112707ce0f288d3a7674e9448a1c7438ca244e9b9d36512a864d0c9289535263f18d48a97b07c4a5e4f939f261fea83cd0790fe94f369e6914ca6a342cc9a85095a12a1fdaa59d4b30ff551a61df9468a6274c4c40751b98f9246e26fcc7e51bf133c6678880e9bdb37b440350cba1961ff279bcf370ff93e8e2d28fa2a8571e14a15530b8f6a4c2a9fcc20d27f1404e8098eb2a77b1b1c9de4d099a1234827fbcff70ff936de6db930c9a7f34fc40650898dee4222a54d4a90ff953461e6880ca26f44dc3fa52bd8eae4af29fbd45727ed50eea1d880c9e333c644074eb99d72200a9e1cfdf2785533e176880c9faf3f5c3fa54cd94a6052c52850cb8b963992a62cabf1482531279bc4992319514e5c892e717093a6674c9452a883128c7544e3b9c8a203a953d01f05f642626a4d07d22e2401c6f286ef0dd635249534e9597463a54a218ba71c76510479b8c612195532e3fd879923a153263c887c0a59f49b48a24e3d9c76510286fd0df288952065c49480a17349ec73b540b9826305437986ed10254c3e4d0930f281534e673c8f0aa02f405c69c90b8a9835304a2252658d86499273ece7d1c7a4b3c5d34ea7900a2ec47535277a4ee3794a63c96f08b625c2a2bc3c528ae203aa62ca5b28dd530ea4c8cf8a8c346b4a3053878ff62bdca3a90ed270d530687390dea94b529487654bf8d1250daa5ec29f293241e440154bb8ea21d7c6f454a9a316227c8c651efa3de201a671cce3295152e63fe85371cc952de29b8eaaa96b220c4065137a26e20c489a53f3900e3d6414f93f322dd515e3f29456a9673aec6f38387205951660839458a963) (ReplayFast.packedGroup 6 0x7ec3c08e0b10060fd49b492c3279a3a948a2933d1c0a4a1c74e88050ea21a0c8f187c10fe6432c7ad4ea583f61e0c3c08f690ada1574778900f23a2441ca654f2185f2200c9b482f305f6407c7ef91eb228a16243fc807f24da3cd47908fe30ff547ae7ef82f305da3da477887fb0b9617449aa87f927fe01fc79a8f0999a23ea29e1c10928a952c603f928a9f1f19f48b84dcf85f62032a45d3551d65427e1918205213e522c8535311868a3b54759540d83e20be440182f305da0bec025940d284a478477c8e0525d53bc60f88f69098e3bc4a2754cb8ff61fe42a285cb0b464b849538f69098e1fcc025900f1d624744a65918f0f364c446f4878d1c3a373a6e5c7fb1b4e417440790b3276e372c7c74ec984020be440183f51c164da417982ed1d92513c43194b09d930be440183f51c164da417982ed03e23aec68c90831df23b229ffc2f323c2413c18c93fe9a7343cc8788ad120c6408c69c5343a6864042988c7f90b961e6497e4d13a36a39d4a63930e9a5707c49d851e983e212ec26384c9214e1fcc6f4831f0096380ca124cff98fa507aa53d4671452529a857cf690aba429c807831f23a14b862a692e0a88f14d4a2352c3a58620342d182fb0fed52d677e916ea587203496194b504021fb48579209276a201c06a949f1d821fdc07e8ee9100633fc8f4808902da058c6958d1326223cd43fd54b5901a52d43f690af278648249da8f09258647ac06a8ec11d4a3854a5087f3111e113421c8577196a04040798e550ff640eca16830110053bee66f920aa85b499c40782f1296539563f690af293e4f0c9aa81271cb132d63f690af24124b0c9da80d51d82527c9e188071dd2200c67f816d02c647a4695808925164c443fd4e159d4a1fb485793b501aa3b048f580d3019e527c42193c324123c2440392c3040a07c441880bd1c2a1fec9d68fcd26aa1fe465a8f69276532d665a888f276532d640287f3196a00c472a942d1df63f9408991331e0a4adc94c4ea58fda42bc9da80d51d8247aca4f93c324123c2440392c30aea15c47b48ee9100633fc752816d02c634ac8f4808925164c443fd528ba6aa43e2752c7ed215e3c24a4f820503e23a943fd51eb8fda42bc3fb85411d5542be40690af25861fb48f5928b0402019c6f991d31dd24d7a6f9c7ed251642bc8f593351be64d8407e82011e1206c43de83c90772355c8c6528ba96a4a2c8f592c30fda42bc8e98ee927554a2ea5a88070fda3c248f590af040a07ec8c681f10ff63a947058e392516200c34687c30b5a53cc9e391bb22593a962ba85ad0f85474e2a08ec123a618328f5d4b50fda42bc3fb85410c1a3f7c76081fb02fe47aa857d4b5100e12a478492c30fda20348578201040a07c43fd8ea529ba426c3f994eb0a9a153c1808fb910061a3495e94af226e37a49f8872f22b544de2269264a95f52bc7ce53f18f8637543cd93f0a9bb3a949618807095242bc0f887fb1e12081470a883103f6080440684a30fda1fdc2a094dd1cca52547ef93550e7a44dc3f984c70ae2445484c51378fee20343fc873d100a1fec0328fab013644dc03e80751a824cc493c92891ed21324263824d226246041ad832519ce49b49d38fb71cb2395c66b8d371cd2413c0d18fbb1c4639aa752c80d05f63a9285ad4af216953ae4068f0929d653ca752d2c3101a0a7c401880709520a6414e91bb1e1242bc1028e15100a07c43fd883103f6080425187ed0fee536c2a094dd0e761fcc73294950ff23a940328fdf226e442c89f90f9287144de68182bb226d44fe3fc87f32216378c7d4913f198a093c8c04f09901a3c2417d87f69e131fb478485411d553c2640688831e11352640287f32492100c6cc91711fda3524377881307ce47b2784cf09101a0c049618d230ff607c49d553b182c60c7ca274f09a586348c3fd81f11e1252d48574f099e12392c40150cb81f2042c6f351df8aba15fc8a84f098fda1fdc2a08807095218347ef8f091a461fec0f8880d23be218c1e691ea9a47203469182fb0fed348e69187ed0a823aaaa23c5cd1cc9348e40682fb1a45474e7ef91d29a47203496187f70a82348ca23880f292a07ec1e690aea88f348c3fb8541101a1fb4a2390cb27621fe2a23d2c303f60f0485753b19a461fdc2a092c3276242bca2381fb29294ec61df880ca88f4b0c69187f7101a0d9c3c285410f06201c3f690af1b4e50ec0fd883123760a7414c88031cca53dca6d8fdf0fe60194346916f29560d1c6f194472415348e3fb8541101a201c3f691d90952348c0fd860d101e172c3fc817f206d53868e88168a56f04a495b814902d13c3e0f88d18a78f38e4705888f278e1fcaa79d2c30af615dc71c8e0b04024a2c9d54ec797463a82961d2c310194a9e2cd9072a5874b0c2d182fb0fed4b0e29e87ed1d564b0c71387f709824a9c84e8e4b10054b0e961853d05f61fdc26091bb1d8e0a7c80f880329b653dc3f9804b00ca53ca763cec710de200a88ace3925194b0e40692c309820bec3fb52c3a586168c17d87f6a58707c43fd816103f64b0c88a853d0fda3c9c7878e650ff20a7c7ef93551006428417d8ec729b653843f98eeb053a0194a7b80a32956442a7f4cfe90ff14b0e40694b505f61fdc26085a30eb61fb4100820503f607c4a5c87fb0ba2172c40787f91b4e15dc2d687c49bb7)) (q (ReplayFast.packedGroup 6 0x520c79d8f4d282244148f08f291bc60e14832915ca15f29ac3c092c305e64b6c8718fe1156e2b1c40384a3137a12ac24b82f9100640fc3f793d1293e415c17d8a3717060bb463e91d9131231843fc8ad125a64b747a28e751d1a43647438a5f145243245208ac314b63d3ca3790d5157e434c87990d71c2246b485791f303e23464695945529b24dac712942506460c941a08ccd23761bdc5978e651cf239cc6458805175e31646d38c21182a42fc29a945f219e47c491250af85f22e0c535878105e64b6c8718fe1156e2b1c82b8ad11e8a436417d8a370ff24b747468a5f21922b0c7a790d521a6201c25189bd23b226249698e751d0e28a45208a5b28de2afc87990d71c2246b4401903f0fde4f44a4f82ed203e1e0c3fd8af7215e15e49b4854f0aa250ac82e829d053238ec7cc8cf91f2e33f48858de3259f3e0c88692ce9f331e0480f905d1c762b447f08ab714d64b6c51b87f925ba3a3452f90c915863d3c40384a3137a26249698e751d0e28a45208a5b28de2afc87990d721da383ca388e251cf23c2c83190ef21ca2de46108783281e438c5638f4521aa38449738c7d0fde4b0c63081fb1f5e2cbc6458f3b2906507c97b87931db6384ca2290bb1f3239ba71dc7f900ca021c3f98f8307de4b3a7ccc78120ce0ea41aa8ecf22dd419e3fc901f1cae3ea4936910b228a419c83283ef076e1fcc1a090351dda05a2857c7fb0ff2201c25187810f0a26247b4855d098e1fcc0328ced201a42bc7cc934119f23e5c9a88f8319fa417414e910aa01b29ac3c092db21c63f8455b8ac720ae2b447a290d90ff24b747468a5f21922b0c7a790d521a6201c25189bd25a639d47438a291482296ca378abf21e6435c70891ad15ee43b470792e71cfa1fec3f781fb1f5e2cbca338b79171a403482e8e3b26a23b9ca70500d94d61e0496d90e31fc22adc5638f451d1a297c8648ac31e9e435440384a3137a39d47438a291482296ca378abf21e6435c7088af721da383c9738ba928ce322c63e878325860a7461094711c4a39e4785906321de3cec7069495283b203c81893d7283952563fd88070fde1e4c8e881691dce39129e8c2f305da0bec17c901f0f0247644c488071fbe4f4471c85691d4e4924a4a856f156e0bcc3c088070fde1fe480692dd1cf549264018e2f00a6012c40287f30d060fbc3099249228a44ec89187511ade4902806c1f10ff20be440182f305da1e0ca6c942523761fcc6d3843924ce203a73dca6b0f024b0c17992db21c62b1c82b8ad11e8a436417d8a371d1a297c8648ac31e9e435486987f925a639d47ef82f91706200c1768c7d0f06201c3f787fb15ee4d542e88e8921a250ac82e880f1452384414e829927ae29048d68c211e26296c402946f00a60c9455f90f321da383c73d900d2852059c1a18cc926e23aca73dcbb1100a40c440787f918c207ec1028b2f1916519ca0f90bb1cf6480c03a93229d4f0be440182fb203e201c9da84a30be6451c77583ef0fe6012c6a487f90b9650343fd4d499fbe026c051829d06ea530c88587fb0ba252aa9e8cfdf05f2200c17982ed100e40fc9e887f9292b172c3fd81f11a3234aca2a8ee70646336c7dd93bea7a34f4440382f91006525445591bb207e0bcc17687830fde369c82e880f26aa17743fd81f11a323bc4a12914d1dce0c9429f8d48a7a34ed49e8549585f2200c81f82fb146e2e0c17982ed0f0247644c4880729b21fec2e585d10ff2203c96e8da7292a3a9aa6cc2f305da0be480f81f11a3250941928ecb29b21fca753ca6b0f024b6c8718e8d14be4324564905715a23d1486c87f925a639d47ef8c7d0f06201c3f792c30ff62bdc9aa85d11d12439c82e880f1452434c14e829927ae29046108f1314b62014a378325158a3d3c8688e11235a3a9c6bf8e8e9d4f2ec44029031101e2b443fc8c6103f608041028b2f156e322c85f8abf283e42ec87990ed28ce39ec7539203033a4f2a9e8c2f305da0bec80f8fe10be64f44954c5cb23be1fec7788578a7a317cc17c880305e60bb417d901f292a417484e9355228e3bc43fd549585f22e0c2fb8b2f14d61e0417992db21c63f8455b8ac720ae2b447a290d921c20bec51b87f925ba3a3452f90c915863d3c86a90df235a200c40384a3137a47644c492d31cea3a1c5148a4114b651bc55f90f321ae42fc9738e7d0be640fc7ef82ed203e0a7414c8375184251c47128e791e16517c831946721de2de45c68ba9292a07c468c8ef11fc60c649e854958bee2cbc2f98fe11fbe31f43c18785100e4b0c3fd8af7292a3cec4078e0d27ae4aa4a0f8c8b064608149908fc1214e4a2c2bc4e9d8f2e4d9c8bf8cf91bb23ebc3e051eb82165092790c053100a1d44a714cb3a7e61a0c946843919654da6859854f0a8a397492c54c383e2530a81fc04b207e4da28ecc80723b21b2417c8802a3d3427c6ea91e8a3b3201c2548e0b0fde4b0c80f82f905da0bcc7d1880307ea4da423191d91e4247aca4f94a90c1a07ec9e68e9d100a1a0c9de937928e6478c76e87f3284a1fec9a187f9206e4a74883880f2012473c76d51eb900e0be440183f523b23c842548e0b08c63e8c9b48fdf23d615c42bd8ec90b021feca5887f8a3b33be40bf91d89e431e0440384a91c160be440183f508c63e8c17982ed05f6407c3f78f21293e201c25487ef2952) (ReplayFast.packedGroup 6 0x3f8440387ef27a252dc29b84c10f061e042bc92132972392c0f4938d10063fc43fc82090a92203c76d82fb253e4a842c29252a4273f849e884c10af214dc909901f05f6477a909cfe127a213042bc92a7100e1fbca5b85370f021fe417c8803203e0bec179929f208a49b484e837524254a9e40384a327a21fec95388070fde4f443fd8e39215e52e42af8db70a6e13043c0901f05f6454499e81fb1fe142be40387ef296e14dc8ec8fdf26aa172c2e890af203e0be417d87f9101e200c8228da720023bac14e87f31982012ca5552a79fc2201c25187ef296e14dc26087830f0247642bc92a70aa21fe417c8803215e52e49b4901f20ba0bec17990011c7641148a887f31dd649b473180a325a24db402592d927d142be3fc853709821e047ef93551cae407c17d82f324da45429e8c7830f02201c3f7901f05f20bec179880327a2527c85785690abe4924a1287fb19da463430681fb1b961fe4a2e91c302ce4024a224dcb8fde463412187831b9640dc88391bb101e41d4906542585f2200c17982ed100e07c468c94d9284a3b9c19183251d961fcca228439200d33b640384a30f02407c17c82fb215e15a4924855f1c721fbc9e8949f10060bcc3c191d90ff633b46898cf91f2e33f49e98dcb28ba470c0b39365864651129e9c29d05323c4471a8eeb27a64d92689d2c305f22e0c535878105e64b6c87190af0ade2adc563905715ee418417d8a3719da408c7468a5f21922b0c86d90e721a6201c25189bd0ff647644c487831a263a1c5148a4114b651bc55f90dd21a238448d684ab092e407c2b492490abe38e43f793d1293e200c63e8c6103f63ebc5979447191642fc9738e7d1d16372c56790f321da519c5bc8b8d1752517483a902f22fe503c6a58c21268e507c97b8edb1c2642ec737900d11563e7474e8db11c2e3b5c3e8914507d218c46fa500d9a9640348a283e9255a204a806d2ad204151763cc879b28b93a2e17c8b830f020bcc96d90e30ade2adc563905715ee418417d8a3720463a3452f90c91586436c87390d3100e128c4de87fb13121e0c6898e871452290452d946f157e43748688e11235a200c0fd8b2f217e4b9c73e8faf19161fbca23901f0ad249242af8e39293e46ec14e829906ea51c481e8e251a7243b4a338b79171a2ea474587990f361e4c76b91451dd6028c770910d1bc606e4a554e8b9842201c25584970abe15a43f7880318fa1e0c9619075205e45fca078d4b268e507c95690211d16204a676c80709461e0480f82f905f642bc2b492491c721fbc9e8949f10060bcc3c291d90ff233b46e5829d06ea403467c8f9719fa442c6f18cc3259d372e2af85690f02372c8cf9144a01b2bdc535878125860bcc96d90e3215e15bc55b8ac715a23d1487382fb146e1fe496e8e8d14be43245618f4f21a2384417c88030ff647644c492d31cea3a245148a4114b651bc55f90f321da383c9738b8303f62cbca338b79171a2ea44038faf1916415c83090d3235a39f43f793d1293e1e1471c8ced094626f463e8783053a3084a388e251cf23c2c83190ef1e76383480687932839403657b81fb165e2b44857856f156e29ac3c092c305e64b6c17d8a370ff24b7440384a3137a4b4c8ec89890fde4f44a4f87851c7233b414e94711c4a39e4785906321de3cec610837523760be45c18e8d14be43245618f4f21a21fec73a8e891452290452d946f157e43cc8768e0f28ce2de4401901f0ad249242af900d02ba3ebc64590e3158e3d148738e1125ce415c83090d3235a31f43c18c6120ea503c7cc94831996507c8f08edb27fa45bc7948ecf06a942be40387ef27a2527c17c880305e60bb417d901f0f0240fc857918d0c1a07ec1218ea526d63aec68c94d91f1240248dd880f288a1e3ca72536ba586201c3f7901f05f60bcc17c880327a242bc30682ed207e4634a4f81fb04863a949b587810ff61514985879926a25394a15925f225a3b2ca14536ba31a527c0fd8243207e1e0c3fc936b206e441c3fd880f2616153c9b4942b24194c2e0fd949f0f0215e48e8930b20121f02857c2f9100640fc17982ed100e3f84857934903e23bc4a068d1929b215e43f98ee706460c9476594450a92401e8038daf1f394d26535878125860bcc96d90e31fc22adc563905705f628dc85790231d1a297c8648ac321b6436440384a3137a12ac24b82f9100640fc3f793d1293e2e0c63e878323b226243fd8af71a264a9c2a290e71d0e3da426390d31452290452d946f157e43748688e11235a4d2456794cb21e607ec7d790ed165e3994a238c8b1c1e519c27692e716f24dd48bc8e7d171a4c3c5d48c211c3a05a47738319064a511471691e1100a2ebc3c992771bca504471e941f08ae382490392011c1a3b1a70ec7fb23a23ac43cd8e1d231d4d267f08ab714d61e0417992db05f628dc8118807094626f44c487830ff6344c7438a291482296ca378abf0fe601942a2878525a633b49a482f9170629ac3c082f325b6438c7f08ab7158e415c17d8a371d1a297c8648ac321b6436457b90e721a643748688e11235a1fcc03287fb100e128c4de8803053a0dd461094711c4a34e48768e0f25ce52548078cf91d62412aa4ad47115ee3f8455b8807094626f43c092c305e64b6c17d8a3714d631f43c181fb1f5e2cbc645949528ce203ca0f8b7927ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35542ba520186ce47649e890a5100e1fbc94d949f2226200c1028c8b03e21fec96194d9100a2ebc90e8d070f8637a47dd939716e6480404d80a1005e411c6a4833b263152de0a4814123c135261aa906d067605048235201a3764802889c29f2225480614f8c21170632e45c4862b240231f474a529ba5364ffc403514d9f7645329ffc04b0fe6131c02993ff10094a6e94d85cb0ff64f4440387ef1a9252dc90494d903e2059c0a2813f23c1453683b87c29a934a6c2e587fb27a242948ec8d490a6e453467b809b1dd604d480f904499ef14dc26090a5100e1fbc14f82992932200c67b84a31fee05ec8d18231253e201406684df09a60b1492b87bc99ef130467b949d19f23bfc3de8dd503de20143b0921b25124a84703812d026a4a347308cbf014545366a48537229a407c17c82fb10064274822514d9a9214dc94d85cb0ff64f448529499229a07c467c514d900e1fbc2518ff703d245326a4d29b0b961fec9e890a5100e1fbca6c8d491df205ec0bf8ea90946530c841901f05f24a5c84e8802a10707c48418145027e47826a4c80727a24a6c2e587fb03e253648539424a5374a6c6a4815b1a92201c3f7929b296e14dc3fc93d1214a476494587fb2582026c77594aaa583201c29b87ef296e4e3475484a327a2429414f829d05324b04401528b900e1fbc94d94b70a6e4f4485291d92516026c77594aba03e0bec822528ba53614dc9e890a52515352640387ef253652dc29b84c10ff23f7c9e890a523b2407c17c82fb208a200c775909d19de0a741ba8d49295642b468187faa957201c3f7929b296e1fe429b82fb203e411417c8803213a0dd42608fdf27a24294a5587fb271a510472854aba7a24a6c40387ef296e14dc17d901f208a0be4401909d214a4a2a856c8070fde52dc29b84c1214a46ec14f829d0532526472888031a92128c7fb8f13046242b2681c5d126aa3f7c40387ef1a0652ac2518ff7046233ec0664e5199ee0a7414c8d49293a0aec7284d498ff2442c6f18fad23ca15da94dd3d1214a201c3f794d925363be4904817b1a92053c02588310fe6420c946901f228d3526403929b1df21fbc0bf8ea9094605ec90493d10ff242948ec901f05da0bcc6a48eeb228e452c2648ef124da1fec79a93550ba201f49888fbb0f8608147e9529b900e4f44a6c929b203e0be417d88031d5602ec02990a726522012755c2ed100e4f44a6c8eab1e1e1fea755ceab0be64b0c40393d129b23f7c3f793550ba2427c72f54d99dce0c8c9f24e5f9cbe0bcca6c8cc723c2413c6968d35276640ca8d1d1bb053e468a9e1d3b101ee4f0a9d9c201040a4eca94dceab0be64f4440387ef25361fec8f4901f05f20bec401942500a6492475a94e2a84b0bcc17681f1284a515497c8570a537201c94d804b00a61fcc40284c727ff407c17c82fb10064ca69bc9248a53717449aa93d1214a47643fc8eab0be64a6c04d8eeb1fbe201c3f7901f05f60bcc84f91451cbe3c348fc904f1a164ca272fc80f0ff2397c72b8577031a06949ff509f9ed2427c87b94d982d24ffc66a8ccf1cad4a6e40387ef23760a7c4018f13100a014c94d94d90ff54a6e96188070fde46ec14f88031e2620141928053053a1fe47ef93550ba2203c92f923d05e60d547478f29040a1f0c7dd929b05924b5488593229d571fe47ef93d1214a476440387ef1d564aa49a087fb03e240fc04d80a11dd6341402587f3098e407c17d91469a0b01f43fd87ef1a0a1f0c9f28fbb1dce489c0b3814523c140fe8dd829f2986200c717804b00a640fc3f98805089a32ca9a0c8070fde3aac3fc8fdf27a242948ec93550ba24a2c80f82fb05da0bcc04d8eeb2296451c7b484c9098e49b43f98e5700964d049ff820519aa05a477393e4a14b38e403390a4a51717342e792a9100e1fbc75593d123b246ec14f8803251638bc025883100a63c843f9914d100a131c309928d09564fcc3418eb923614a2e14f880305320a742e89355100e1fbc75587f91fbe52ac8858de32516028c79a91e523aa44342bb812b270633e426482051baa39248eb52a9900e1fbc2518ff703f645329e8d1d9100e1fbc3c093d11df2482495484c11daa52e43068231030a392c2518803203e494c8a390011dd642743f9829d00ca33e47cb8cfd1e213b5695484c1100e1fbc9e892091df21e043c2901f05f20bec8a3880307de1fcc76a85cb0bb2477c7d987fb1c0a1d4c8f08d970af234049888375233d34067dd90770f81365e03281ef01f6365a76ac2f910064f4477c92a909820bec80f914707de1fcc0328eeb22a21e04929834505e6201c3f78ed5241247643fc8d0124da026c05187fb23760a741ba910b1cae52447f18df9215d4aa69e88ef923b2201c3f7817f1d5239949548e390ad23a9a954c2f305da407c9e88ef9100e1fbc0bf8ea91fc239940bd92a905f2200c81f93d1068a0bcc176901f1df2201c3f7817f1cca3aa40bd8ed524121e048ec87f91a021fec0f8944f1de23a9c8a88fe300d249b49644d018f024d542e8905d24163acc14e82991a02442c6f18f35221a49b48a553d1900e1fbc9e88537296e4a9c3068ea91fbe07ec12152a7900e1fbc9e894b70a6e1e0425192a7242638e47258803203e0bec822925329864272857ceeb1a921fe2929c4c12492201a960c04b10624b043f95213a54e) (ReplayFast.packedGroup 6 0x3a2674487f525624a3c7258802a51f1fdc2a087f50b42201c86085cb0ff6079c2eb85d509464a3c39d83ef247a4ee485083f307d21fcc8448e2f223e44f46c0881320a63514402919f046e4c04a4491e0a27b1fdc39d91111dce44f40bf8ebf253d447e3ad8f751b0244426a2cdc11a8a447a958c7f70b42150475484a3100d4a3e3fb85a10a824a3c3fb84bb09924ac2947c7f70a821684947534f809e1fcc24c934ea8c34384a3051d99fbe17642e892270ff14ae695c8fa8a2cf153c8b34f278fd23c9a852cfe10af54f463c2926f0ae1527e9378574a7ff296c73c8a42a86b0daca1a4e65a1961fca94dd29b0b461fdc17d880c9d873b6c7ce8ec29d134a6c2d187f705f6203294dc80d11064a6c17d87f6a537201c3f7929b1d123be40bf8e649d133a249ff88069d133a2440387ef2536527c9e890a523b24b0c2608537297218342518ddb1fe23e5c67c8cfd0ff6526404d8eeb05f6407c8224cfd99fa52e4260949f214a41442a281d5220636dc3de82c5058620147888eeb262e42049bc8e709bb7376c9b152c39d12201c3f7929b27a24b0ca6c90a726fa4e34a2c94250ff551660b38163199241b4767949f214a3bcc2a2945901fa15ec3f98439088a11349468cf9273a38fc9b38ecd1dc23794401901f23c2137c6cd8e050c3242529c6c80727a2536474490a726fa059c3f7929b293e42948ec938d23b24f4494d90a72586201ca6c8e8926fa059c0b18cc920da3b3c3f7949f214a3bcc2a281071c9e15ec17c942523c20d0c3f98445100634d40a58f9719f24edc8c78e351e320b0c9e7537d83e208049f187faa14f4b0c40393d129b23a243f7929b293e42948ec8f69099212ec26390a726fa05a40f88201040a39943fd84f109de13b42a2857524e23fa43e18dd528ba37a46ca8d911b9a0be48b15271a4e21fcc8899318a4e31fec938880ea6331fec2a285750fe60d9c17682f3296e472c7589319295e3b3c1aa906d06763bb466a8cd71cc200bc0158d49102208740e554af90061feca5791249d133a249ff8806a46340b491881a50aed3a2640387ef25363a2477c817f1cc93a263fc88070fde4a6ca4f93d1214a3a2429b94b90c1a128c90e8ff11f2e441c8ed8f910f85487640387ef25363a240fd94b89d131fe440387ef2536527c9e890a523b24b0ca6c8e8905e650943fd921d02c6059ca148cc91d9e47840a592a9101e49c43c9918725264b6415e82c30142338c71a91bb1bda33e2954d2c3100e4f44a6c921d02ce058c66491e11a6a3814179942906860bb48e587ef2536527c85282f910063a24a1282fb203e47643fc92a906ce3c1c88b8f9719f233f467194ad25b240ac7eb80a327b2201477593791c924512a56c8071d9e1fec40193d129b21fbc94d949f214a47643de927122ba337c9e787f3295a425c7a994af26f2370c402912104f6465a9e7d3cf226e52bca5a4f538ff6200c9c190970ae252bc8b791251dfa3bac6fd8f10a43b4f4474488070fde50943fd8205243a49c4407521d900e4a6c3f781fb05f2200c10293d11d12527ca1287fb0402425ca5785770aa2445c2b8938305e60bb480f91d90ff2536453590a5131248747a98ecf068609ec13a906726e63bac84e919701460a7410d91cb21f64e7c8cc910aa6e744846e187bca0cf1fe41b382f910060bcc17d901f293e4294892909d232e0a7410d90669ea73d4c5d887f906ce201c3f7929b03f6445c4de92c305f2200c10293d11d12527ca1287fb0402425c2bb8551165e322c55b8af705f628dc5c182f3203e536453592d3214a47644c4835506663ca49b98def0fe64a3489b90b5228a503c9bb91f91cc60ea43e18c210b6a16dc63e8a53134640fa6f7c33d06761fe481a8169199e05047c19047005e37ba7a9d1d913124f44852929b100e1fbca4f8a6b0ff23a24a1287fb04024e0c2bb90970ae207ec88b921d06ce0be44018205295e154417982fb203e4de47a98d070f863bac886909d1f7633bc051829d27e64a2488592d520ce44d478c8cdd01520d0c19d8def208d48764de88070fde07ec96182f9100608143fd94af165e322c1008ab715ee0bec51b8b8305e6407c3fc92d3100a2ebc90e868326f2341c3e193e529764abc89292db0b6e4e5c88689a326f6308463e903fa7f6507a9c6c7fb271a445c67c903f03a6341405051979dd6443484e8cef01460a749449047232e442a892c7fb224a44846ca93f0a553201ca6c87ef293e429473292a903f63e5c7f88163253a441c96c8fd70f8e48bc05188050ea21d7c40181311ad64a7a744c80727a253643f7929b293e42948ec8f69099212ec26390a726fa05a43f981f10402081459794a91cca445c3fd8497095614d427884f309de13b44de8a371442444c40182f31d624c64a578e8924e2203a744d2c3296e47649e890a5100e1fbc94d949f0ff2444c5c181f115ee2b441008ab714d64b4c4c48e750ff63a24a69942321922b0c7a790d1217e28a452082f325b6296ca378abf21e643b4a338b79171a0bb48e59443158e3d1487390df10064b9c79c91a721c22df48d48205191653649008f53176251c404d80a1005e411c13a8d48a8e31fe49698ad1053a0a64610947118fa389473c8f0b20c643bc79d8e0d1d2a49ec92891e11bc6442c0ce8ccf27b13d4e40193e50cce3d4a98cc7fb0a9e)) (q (ReplayFast.packedGroup 6 0x51743fc52839b0a4a0a99ec04b267935866c38d609d873b0c403505f8fc6417a699cd330fe947ae8f593b0a3bf15f48ef5469a8d2203a7ffc31b1ffd522e2e8948a9d43528c7504f27a32a3c9a6d0d4a329d140e666490389b2746546c95129893e44a28c5d18b0ff94ba697487faa26f1e0c89b4d45a53635126e0d29b1b81518e6c49462a5cb514497294d2a49f3da40d48570a8fb052ca3e52ab8a8a4aaaa2dd1531b82201a7a5cf4b28b535764028baf239a51aaa31d46324561fd2721d255041241fa705c43d1c1540960278f6d1009382e70587f49a731d3c3ab8de8a7ff3d3c86e8ad1157e408c9ff946ea237042c88d50a1a876428c40190a1277146f63fe9155237a453a7c7c8070dd63e3aa62ce85298a34e27edc80f232245841b18fdaa5630bbc40652198ffa08348a95361a9463c5aa3ec14328f9377e6ef8f24a67b38bc807528f898243f28cac5370fee0bec4065389900e1fbc9c452d58fd2375aa53cb831e72469c870945129aa2b1c7a290e721be46b452f90c915863d3c86890bf28a639f46f4924b294e521a65bcdad1b663bda6a8c8070c1a48f489682fb1ace19fc8a391511a7635e494d87f51eea45027d0cee50f793cce40287551e6535d66ba8e2f081a058a8dec2270456088c1179457237a4aca85cc805176242e29f5c98925a63d0a915c9a324562682a51c80d0b460bec3fb549b9cea3a1c5148a4114b643a49108e7929361fea86bd0d121ae2bdc8799221294552065bd8b7317225202a35ce8d1cea3a1c5148a4114c251345638f451d362b0c7a790d521be51bc55f90f321ae517ca35526990be05a2979cb8f171a3dbc5b9522d900e1fd491e86dd1db61b94791922d0ae53fce40387f50d0610548474e899b324cb2974c1f325d14ea63d08f249cdb358c6d985af1cd9433640386c31ff1459e15c839ea7134a6c9c487f4a37f203414c91be9ab7168c40682fb0fed35863fd8d611ab641c48b3547b857e378aa43c80317064e5c7de52839b1a36c4a079282a92f1fec57c9221292d43ae79d90eb290d3e56083804f1f293a862e88f36a01f403c3fa52e9a5d21fea82ccd852659403e8389142a50317443f2860c9c37386c940900e99af335c73054d785e6535c8f0545ba8b64164750947b1846433493093a8a8bf43b4a2f8af9293639e29c7d38f0fe93ffe77387c09ffb3ff43f788069e8f3d1c3fa4ffd86b24a6c3fa88071ffa3eec7ff8e89045a3fcc1e6878506e60be4401923d25e61fcc7cd926524d21fec921846927d549a67f9929b0fea201c17c880325e61fcc7cd878524ca3ff47dd8fff1d1208b40d5835f0b7a49a40d38fa0a4cb111c93252f385f61fdc2d18ff306b24a6c40382f9100648f41b987850f7a3b9c7ff8e89045a08dc97990891c5e44646a88cb6a5e73fcc1ac880705f2200c91e83730f0a1ef47738fff1d1208b411b8f13100a4c149798cb7996e1832744c3771d1132de1ac929b0fea3ff47dd87850f7a3fcc7ff83cd03560d7c1ae87cd101e3b9465b904f0b964b548ca87fb1bee02c477e844b23053a267f98fff079a06ac1ac929b0fea1e143de8dd51dce3a24402875f02fe4a3c1218fdf24724cf43fc85a10c1a41a48a082fb26c20be490c88029d13201c3c2835925361fd474487bd1dce37547fe8ff31ffe0f340d592b104860be47ef9239246e200c91e90250c1a354498287f31c86486417d8d5d252a22ac80f9093249e4d846d0933d1b86458a6aed29b0fea1fcc7cd923d1fbe201c9c48d991f3a42249278d5f1aba35648e2906f22f6186499e4e4385f61fda812c78506b23ffc0d583cd2562090c91c87f90b420bec3fb52b182fe3ffa9b0d01f0ad645127f9d29b0fea128c4034e89a5361fd474484a3100d3a2674487f70a823fcc2d1860c9d133fcc744860d0b4606ac1ac93610eb61e1495888051ffe05e407e90251c8638bc3ab8ff325361fd41ae919d1dd23aec40187fb1d62201ca7b8f491aa93a260d5835926c21d6c3c292b1100a3ffc0bc8ee7260a1fcc7218e2f25361fd43bc8ffd212648cc22394369fe74d843ad874f1dce3ffc2f881ab1fe6172c74487fb266a03f49764ff39ffe3fcc40783c106b24a6c7fe8fbb0eb63b9c7ef8785256220140d5835f06ba1fe41b38f9f1d6640b43fd85af1f36450c3f98e2f20863bb47a0943319e6063c6f192d51f6245c2816c7f90b62062c81692291a1252ca7f9cffd1f763f7c0d58ff30ba247643fd902d028a47827ffc2fb06e63ffc407911f0fee52a42e887fb0bb21fe47f98fdf03560d7c1ae8fa91cae347c80d910a9a3f347c75d4fff877e3ffc17d87f69fff0dcc1ac929b1ffa3eec88f81ab06be0d743c294a91fbe1f3c65b8fff25621504402918b0ff2491491e88031a7a3c047cd85af0ff6489c0c594b29fff0d647fe8fbb223e52a47ef83730f9e3acc65b87850f7a3b9c0d5835f06ba413c17c83450686200c91e92d5032e3fdc29b889f1ffe4f2477693eca23f4a6c3fa84a3100d4a3e17d87f6a087013c82152af9c5e05a2986c7512619492e92592af0ff247fc3fb4f0d82223c343fb4f319bce0c647984d558ff61afc7ce86c31aaa4cb2a45cfdf291534c66988d091bcd32e63fd90711bca1e6c8c351298a7e0fcc343840b22513f467e88cb8a5631fb47b6518ba3162294754545396fa514aa19d4330ff1) (ReplayFast.packedGroup 6 0x38bc0b18167199205148f0523ba5721fdc17d880ca0e3370c69687fb265a41c42af8f249d7b46ec3c290b3214534666e18d2d1a323af47178825247645028f7cd8b1ac14ae695c82f310194ae66e18d2d257217fc8ca832303fa05fc8f790091fea38bc3f98445228147be8f7880d1b86347440792b90bfe465419181fd02fe414c8f08cc902c638bc8a050539a5a4ae42a082ed1d761fec17c880324de17fc82983cb064605fc68890270f2642a48c384731eb2512a8f7cd2d1a3a203c95c85410c0217fc8ca905307960c8c0fe817f086e112c40682ed1d7634548f790391d9e376a8f7cd2d1b124ae417c8803088a1fcc22584371a3a203c300919503fa3d448f78804a4df052c0a191e09a2b34b43fd84450fe6112c7919071267a1e840b191870296432a68ecd2d2572180429f85350bfe465482983cb0646407c0fe8d5b02fe34743c28d1524de3d843f98ff528522034976835706e63434a5b8ebb0ff641bc7e8943d27c61fe410687f9239607f49e680db1f963f1c7d68eed1bce442c823837b291d3f46696844b0ff6200c0fe8ff5099213bc75f934b0ab63ac499e88051fa2463a837d26f0f0a07f467c5429900e50a440186c3101a1afc6968dc31a3a345419192b9232a05fc0fe87851ab649bc7b087f31fea343475d87fb0bfe0f2c6998f77238a37fca1e93e30ff20834837542985f2203268ec3cb1a3a50a48dd90a2a8534ae42a086010bfe46541e5832303fa05fc40682f305f2200c40393891e263b3c40293c1285134760fe832320a60f2c68e90b3257218042ff91951ab605fc40682f305f20d9c401923d209a0dfc7fd839ea09b1fec82684ed1fd13fee6968ebb1a323fd491d933aa09b34b46e187f90ff61514820907f1b4a3c8c99687830af54ae695c880699f3370c8a091c50ae14ae669690531ab6128c3f7860ca38f1fe488591e6a0a717e42fa9052a39347248e390770ff2442c95c8f56a0a7414c4028cf924aa0c8c80f81fd1ab605fc1e5880d05f60be417682f322a2200c82687f3009e3fec83b85cb0bb215fc3fd943d1d76395c9b7839f1fce33c4a3d4ffb9b8634b480f8d5b101a0bec17c8803209a1fcc67c9151228e34ec6bc88070bee0bcc1e5832303fa05fc3fc8ffb23761afc31b8fa7214643fc8479353286a203c7fa8fed1ee93e9e69687f927a20dcca1e8f231f4e37fc7e04ffb8ff2370c6969053100a407c6ad880d05f60be4401904d0fe6013c67c914707e6454469d8d7905e6201c1e585f724aa0c8c0fe817f247a44b47fd8d7d1ace3b3ca1488131eea3544919914308963bf49068f7d08e247ec7cf50539b8634b42fb880720a6526420a8e40a0a7370c2fb88071c5e39068479395101952666e18d2d064617dc4038dd10fe605fc0fe8ff529320f2c67c9255203e356c0b1911b1c82332481c9151228e346c7678d791a7645c48478d6720a620347c786ed22c152666968cf90646407c0fe8d5b02fe526498d813322a2451c6bc8d3b1a5a17dc3ac88071b021a248298d6722e152662fb8cfd9b86201c344908e99f3370c26387f302fe3da419181fd0982058c0278805238a17dc403908f272a20327cbcd9f22e53fc63d091869bb7201c76d91709b4307cc1018da0a9733ff40d84da19b421fea961cd2d1b16363479f5489900e1f9c7c2513d9b8626ea696cdc30fe9413682687f6a3f747ec6965461a8a2510c82b8ac720c243847428a4114c2461456190db21ce437c8d68f4f21a2518485f8e791cee36d4a339475298a43b29f6c033013d343e3fd8d0f19b63af29e4d11b2851489e10393349a7b38e470580a0a48b05147fa54138ff2134ca09501b8d1e19fc7be534b9ed21304263934b1eb55026a048e9aa0171dd4805520b8b4e482a68fc59d1de5462e3fe91952315395e1c1832122cd4d869b087fca95345b47718e28a23f356c30651d98ffa08241de9152a30b432474d8a6b2726296a69ccd39230952ce93481629dd315d470594a3249e126496591831c5e3cdc3e187bd0b6e3b9c7744f3783e607f43fd85ab1e6d34269588802a7c31fec2a285e51e49345e5208a431472408c73c4e338fe6013c8658e331cc2345c9f04e5da1f2151472e52298a9e4c1a7d8c8070d063dc2679cef9232a455a93ad2750ff134366878d0d23c143ae87191b51d0e38947428e1f14be432456490c31486296ca378ac521b6439c86f905720c2438478590631582437486890bf16fa46a4a2994c521d6430c785906321de3d348118ad09e831fbc40350438f7e22c43e1502d83ee1ff43f793aca3cf3d5c8f38fa8a5db0be4406533582fe090a8a2c1fd22a54a6e3fb929b0fea3d742bf82f910060fbc80f91449aab3b9c3de4ee982d2217c3fd519d8ffa1fa48cd549f8f0a527a837c80d06ce3f0487c50a5a14a460a8cfd19f0af1458e71c9162a9e31544a7853538bae177c9a94d81900e1a043bf8d8122e14d5e8898802a417382c2b85161901e4584905837f26ad53de8dd929b0fea0a7ca7b88029ab3115c8bb5163a2261fca852d0a50af14fbe9f7916e9b87203494d87fd079a07ec0bf80d5229d3c3650f8f0d144136d66da8dbb24954bce5bc92f2a76f1fec2f293b69ac310dc6b04ea19d421ff2793cf270ff94d868ca93609b27528c6c954639b0a518a9d8cfbb0f85447694d911d0fe951aea4d946aa8bb))) (q (q (ReplayFast.packedGroup 6 0x46ec8d08dc12712334c7178ecb01ee35dc0b14cd99a5a3f842b78785242238bc91c521183da3be440692f92786201498091e09e833be4406918d03ee48e47178f410ff64be49e18805260247829e1c80d2346537c9e14f41a47238bc72588030a82201c74486831f4534b669687fd0fde201a696c80d05f634b43fc8f41101e1f8c4034f4183ee08347a0921e9a5b1fdc7f0856f247238bc3d487810f06515c2b38561100e1f8c3f7880f1a5a07dc0bf921f1ef6486492a8f930ff645fc26f8ed7242238140b6810901ee4e8a696cfe10ade159c2b687810f0a407c406925d26061fcc17992391c5e34b47d98d4103ee041c7028e61036233649d14d2d8a3e48e2a30c3bd041a4cd295ad2b50ae13de60f28f78a27b44f4a30501ba03634b2875d13d21d5370e6e194a8a14b370c8524d17a27a345aa62d13d298935d66ba8d2ca7ff44f49ff4e439c8634b26aecd2d227a3572a2dcdc328b54fae89e93eaa45b370c9164e1b9b86386a894d1291a5949969328d2ca71f370c9c74d619ac234b2807cdc3201d3d1e6e18f46a8d734b489e946a9d13370c744545f9a5a44f4a2f549b9a5a44f4a4d4cb9997234b2996cdc3265948ae9158d2c9fe7370c7f9505ba27a416a67accf51a5939e689e8e789d0b44f47424e87a27a3a1a74bd13d1d2d391e7238d2ca65f4cbc69650c1a18234b2a0ad4151a594f6e9ed8d2ca7f744f49fd53c5a78a34b299dd33b1a5945ae8b58d2c9d2344f47484d339b8634ca6e8cdc31ba141a68348d2ca0ff41fc6964df19be234b278dcf1b1a593f3e7e78d2ca6374c6c6964f939f2634b279bcdf11a594ce699c8d2c9cb7370c9964e299b8638a28a0cdc322814c7e98f8d2c9ca7394c69652bfa57e34b296fd2df1a5942266e19088a48f370c923524da49a34b290ad2151a593d3689e8f4c9e8744f47a150c3a27a430a863d13d218d445e88b8d2ca11f370c8475093a12634b279acdf11a593e6e6e18f9a9ec33d846964f5d9eba34b27b3cf671a593e2e6e18f8a9eef370c7bb4d479b86351a7bacf751a593d266e18f489e7f3cfc6964f2f9b863cba796cdc31e593c8e7918d2ca65710246965421880a34b28c1cdc323053b062338d2c9c9b393469651759b8645d283bc4a11a594f4620a8d2ca93f103c6965053881a34b278bc44b1a593a0624a8d2ca9a3126c696534f894634b2774c4991a594ae64498d2c9a4b10dc6965231888a34b2927c46d1a5947f62328d2ca59711fc6964d55890234b2804c46f1a59347623e8d2c9cdb11cc6964d2788d234b28a1cdc3228548e66e19140a7034e0491c50599b86362482c52ab83ce1fec0fb93f5260e4aac407542b9ab61fbc2ba85b70f854e4669693b5272147be69687fb101e49643c991eea7eb1f8c9fa4cd79c5e335ca1553039b864c0aa15cd2d1c5e10540b64fb59b8645028a2d23b228941062d785b720814d5e9ab87f2a11b370c8468d2c9ce33e74738522383ee3caaa07d40f100d3a66a378e9914d64e4c78550879a5a35dc25188069aef528c0f687fb03ee203c9d687f91aee497c4068ffd077e421a6bbd4a303da1fec0fb93ad1d5246346bb820310b2203c91183bf1019488e3fd8fdf06aa2034407833b067a0ccc3fc82f906ce0bcc8f0880323ce488c03c807b1f6a498ca158d269f6b370c0b48e2f0ff2203c7da91e700f201ec9318805261a1f0c9d88e6d2285488e3fc8ccf24453e8e94a8804a6c320349b082fb0fed4d866e18d2d26c21e0c7d18e0b29461264714846307ea392c40153619b8634b49b08fdf1f463474a5190091c1612646aa92cb23061ef43e193b11c5e149c2d787fb24d252cc2bd857123fa493c9188107034a04243fb8ebb0fe60fac23188490b0234929b0cd2d26c2201468e8499294618348ca92b91aaa46347d190091c161ef4774934f19f24e24a688e80a6c3370c6968d1d0932528c30692b91aaa402470592cb1dd241a467c4ee99a5a370c95c8499294618348ca918d2012382c0fb8ee8a57334b46e1880d0f061264a518fa31c164ae43fb82f910060fd47148462a5730bec4064fa39f46200c3648806a4d338bc9344fa385f22032934cf6924d2471268ecd2d1a3a3e8c95c93609f4734b47d1880d1a3a528c705849924763c5c8c68fdf20a6527c9e884ef08c621242c083731f59414e69694a3093248ec8c68fdf1a3a3c5c7d1880d20a60c8c8048e0b20ee3b042778463109250840f987fb26564d5479a8d0b1f5233448f054219b8647148a04ea19b86080c8e291409d83370c69684991a3a48ec76094a31e2e3e8c4069053064640247508203259638bc834880528423a3a750cd2d1b8641dc3fc94a3093248ec8c68fdf101a414c70585791d42203c1b38d0b1cb63cdc8c14e5b9b86460c2d58e5b23c141de6968dc32946126491d918d1fbe203482983232012382c83b85d9275a1fec0f9839f26764b2c0b18167238a336c0a294692802042c080929b0fe53e8e696880d20a6528c80484991f4648ec8c68d2d23760c8c24c82ed05e636a485193550ff607cc68c4da99a5a370c7ef8e0b294612643c2949f27a20dcca788da91ed238bc8e2816903e636841c88fc70ff634c4a454fa39f462032829c3c7101934763fb82fb10193a86a51900906463a82804cd2d1df205fc78b4ea19a5a370c91d93611d421fec0f9880d2596) (ReplayFast.packedGroup 6 0x3c9a786ca21143e3c347e25315a8ae4ebc8a94ddba7a2450a8ded3b52379458e7ae91630af1502e3fe934f1d513dee0bf8f7a9d33408c74c545f83ee487aa03ce6d22e944660bf91189ef33de43fe4f33900a4bd426093d11e653a6e73a8e8714522904530944d29363a6c5648ac321b651bc55f90dd21aa437c5bd8b911cfa501c87990bf28be40b2a03ce751d0e28a4a4d8a4114c2435c74d94069a8b304c60a8807269e1b843748ff71e4614fc6a2940a9a633dd4294502983e640a409f816c9f8f33946455261982a304c164880724c2203aa1acce5101933d6843880c9a53421c4064e339c66378a8e1c7590f813a6696e87f8a1d343a474c5403a1de405ca014ebb99ca2032a01ce792805380e8a78d75276a48e2931d195269e447a685c7ef100d52ee0f391ea9b5b01f48858fbf1e3f0a7415f8f1ea0d30a7c9f650fda4621fca87dc33d273d3bee407833b1df60d52784cf091ed54e7e9cf90fa99cb528c91d8ce50f7243f48348d2ca1fb43f40f987fb072a0e4c67287b90f763b9c91d8dad210e528ca5d9069231a4f9c9d68fdf26aa522c4078d0b067a0cec3fc82fb05e647843fb91e7199e3d8403d80790fe640d493154bba1fa07cc3fd8395073233943dc923b100a3bcc75fd4a3100e445c9aa90a29de7468c9a78806a1fb33943dd8ee71b5a421ca5190fd0fe648c467c934f100d43f687e82f31b5a33947738ff50f721ecc91d94a31de63da46e28ebf0976013c40294bb1c060f1c75d87fb238634a467a88069a533f7c9aa85d11a52203c6678de69de736b46728ee71fea1ee43dd923b210e528c2bb8571212e53c478b8807269e445c8e08fdf1de60f1c3fc94351f8e41b46988ecf22e2376c77e93149de748ec67287b9210e528c8c687bb0aee53c47738dad1de6375c8a68d0f25d251a2672cce51b5a41043fd81f329ae0c8c68cc2ed05e63462a6bd34f100d40a6865902929654106820923b210e528ca6b857729b6466c3f78806a33746342d687c6a9b74d3c40354d7a08248ec84394a30f6e535c3fc94db0af2466c9a78806a33746342d59182a9b71edc3c1923b29463494a6d918d23363f7c9aa880f0772369c40391bb053a45b41798efd239253d2a6dd34f100d535e3d887b72082339491d8dad210e528c2e5854520e64eb49188d1d0fe640bc2e481f3028e0c8c7fa5041a0824d3c4035041a082535ca6d8ce5247636b4a51918d23364eb47ef9355101e0ee47178f690646342c0b491e1199f333c66a9432a083535ca6d923b294641048c69239228615a42d787c6a0834d3c40354d7a9ae1fea847c807269e423aa6bc1f31ed233946d6832302d604fca6b54db8fde201a672d1952476528c6728ea9269e201a672c7ef100d41a69a788069b5b528c4038d63a69e1fbc9955087a946421a809c79b0f8553662e887cd0ff61f0477394b2a10f421c44194d8a10f1fbc403502da8ce3ef27fed31f0fe55366403934f29b2463491d81f71ff95366403934f265653640fb8d2d1d5207b43fd8fcd205a4d5440787f905f2200c17d87f70a82421c1a093651f76404a995cef902fe3aa29a6d12d1ff23b3c9a654d9a9b2201c9a7932b1a5a465417d923b1baa1ef46b18fa10ec24bd497754d9900e4d3c99594d91b5a41a44028f950fe648c48498ce529b60be44015069900e4d3c7b68cfd247641a47544dad900e4caca6c934f1b5a20146e887f3020e01b47fa931b208252e26d6d32b100e3e5417c87f310063e6c918923d2472424c6d691c51d1e15ec7678d5f1f3a44b27fec807269e447c17d87f70a823ff43fd93050fe638a49959242a60b465477c8807269e041c0368f952972201499594d920d23fd4820d08f19aa3b3c8364e299ffa1fec403934f231a201c7cd8e7122da349c7258803226e4cac9188e291dfa4ec43e194191f3e4102738ce6d1a4e39c27fec807269e447c8c6919505f61fdc2a08ef9265653647fe87f3260a041c7fa8805263604fc8368ecf211d3ff6403934f223e46549188807269e447c7fe945b2421358e403934f232a447c99587c30f9a48f49775013900e4d3c8d99013247934ee995880ca7531fec73693a8a2a31fec8a391511a76358c992917e9fc3203c4038f9f21fe1ba48dd916ca14b394c7f68ee4a657159c2b785610ada4cac8524d2d8ffa4654754532ba65615bc2b38d2d1fc2477491c851f1d524c0c3f981070a32149c2b08785277648ec3d887f3020e4974781917f24aa488a9ddcea903ee1e143e092b324ba447c78193baa65715b42b78fe10ace34b48ee87f926061fcc083923927a2201428f932b284238bc8c582fb0fee07dc3c2925d1e0206c4401929f09b21374403923d02fe359493e832505e6204c0b7867f19aa44b49d18d8f028a396c3fd4d639ac635e440951dd901a220c40687811a5a3f842b785610f0a47743fe922303ee0bec0bf92550fee516c74f945521461fec179935123a205b40b380f71ffe4782a2dce2f247151560bf81f7101a4be474f94df05e6515274fc80d2376201c72591a3225a200c74f8804a3bb20343c18d2d0ace3f842b7878523ba3aa488f81f702fe4954a2d8e2f1f461fec97c93c3100a4c048f04fa3901a4d549ac8e892142468c7d151dd9a5a20348ee87830ace3f842b787851df215047a08fdf0bea33643fd93ad27ce4d5482e8d2f100e)) (q (ReplayFast.packedGroup 6 0x518c8da8e871b1a3614a078ee913124b4c7128e8523fe387c53094431f16432482b901315922b0c40690db21b24384817922114b651bc55f90dd21aa437c8d48ec11de63afc57c90d1217e201c610934f1cee519c87690f315a2375c40783bf1b4d3b063f788069d7f1ff47c5880d0f0a3bcc4418ebea0131fb48e1502f965e3a4ca3191b51d0e1ff46d88ee913124b4c7128e851c3e510c8ff8a6121922b2482b8f8b20262b0c86d90d921c22ebc8e68d8d1b0a503c3fd8af70f36439c81790df15a246a47a790d1217e308473b946721da43cc55f946f14b6294c528926f10193e2e3fe94690fde201a774cee91f1536c63fe8db10fde201a6d8cb2f1cda2be474987fb2442438c82b8db1156e2b1c83090e120123b046d987fd175e4734a3191b51d0e4d843e0946913121d7c3a892d32496203471294d314523bcc8ff8e7914be502452d8ac328de436c55f90e721ba437c86891a9217e46bca298ba71c7a220c17d82f920ba369c3fb8a3710062e0c859880f298a44a465b90ed0bb21774a338ad120924bcc5b9949717462e247a54db18ffa421c4064d219a4236c49e88763203a200c17c880c9a434f444039143269e3482970c7f7146e53128ffca41148628dc8ff8e789a43348497087fa9d534654a518ea89d2729ac9e88e93224e450c9a78806a24f528c8ca8db3100e449c91d87ef28153a4e53592e10ff634863fe82071a423a4c6d9817f22a64c541e5912e9d271ff410393d11d2645527b2c3c910194b863fe8d2125c2081c3fe8d211b124f44736917525c2083440787a124aa361468793b52752157c8c3851b27ba4692690d3d11b1236140f381fd02b21fec6878763280e4ed46908e2d0abe4fdc83f52e19b12361468793b522a94e661ac880ca4d743a493554898d1a52226eac5451eda49546ea9399041a081c40787931e4937562848dd4a7334e642ce87f705f620329ccd39925c215147b692551eca48dc3c99285231d3d967b68f65101e1e043b0905f100d48de260932b24621fcc71c85451eda16ec91b901f0f023c543b08eef19ea203c8ac914f25e24ed46ed88051d264e9471785111a8244ac08290451b3a20348b9863525dd36766cf8d9d1e7948de9958f6d246e3c8a970c4c126563c5c2a28f6d24aa3b6476b917925c23bd43c3880f28ba3d92995c545265641ca970c54524aa17248c78209101e1e1c3d08de91e464b826ead2550b92463c3cf92849edb454ca518f6d22a646546ea942b2502203c69694691b2618348a993350f0a20349ac9355237621bc8d1808b10062014784934c9edb454c3f788069bab50d48a9542ba2a64d3c403511fa32a4c5488f4d839b0a360c7918574a5e33c5c9028ee325e23c8a90bcda3242d490e3fe81eb23b1404e69d8ab69ec30bec82254d7a9ae41b667587be9ccf1fec284879926394e9e9e891429b831f8c3e04ea9a03e41127e6ca4114c13d0e88c87f29f17382c7c5547f9f9e378c9a291051c4340c485d91b51d0e51447108a4114c2461456190c321d22afc86e90d1217e510c5638f3921b6436487090d521be46a4a07941f28fe43aca33947521da36d48788f4320c54b8626092e10a9a4cae69d857aa0833be48ca8ed2a3d752cc8b591ea9edf3d3c86e8acf157e4b4ca4d946ea35b0bec40651a9a35246b47b78b7aa8d3203440394690ffa4d3c3de8ee72082421ca51932b1f9a1fec7548dc124d215c2754d0411f9a1feca3487fd100e528c9a7932b1d521ef477387c31e2e48c469287f3286e1de49d3880f1cce48347ce82f910054e9e76783bf1a320be41aa885f100640d434193a710093f36a3487fd100e421ca5191171fbe4d3c9958ea90f7a3b9c3e19041275a3f342d685af101e15d42bb91431e2e34947b48e2f286e05a47678779199e220c8365469900e51a40bf934f101a421c7b087fb2026490ca158f171a4a37547914f61a8d2356c406908720820bec3fb8f610fe6201c9a7817f1d8a1ef477387c303ce33e47fa8f171a4a04fca1b8ecf20da3db43469025100a48fc401542ba8564472a34c80d28d207dc9595469a8d20bec3fb8ec5100e1f0c3de8f171a4a4acc43093f503ce203c3fd90131e4648b46ea939124aa441c7b185771b8a51726ead22d20260bec3fb8ec5100e37549d887bd1f4245b46e194191dfa3e7c3fc8d1f0a8a37148424fa1a026201c7ce9385100548b617d87f71d8a201c9d8859d0ff24e047cf93910dd248f49c28802a8d30bec3fb8ec5100e1f0ca34880f245a4c1c7b18fa1256548b60fb92b29f4321840f387fb0b6e4e448c15469900e4fd49594ec5879a2032820d0411d8a0f344064ec5a732410476287f9100e4e043de84c128d24e444068fa125de48b491e8d830d863c5c377908d05f63dc480f9109214a147497d522da9ae3b149cc84c120823e8491692ee9d8b201c3de875b0ec237543e194d72732130482094691a3e167476b8ec50ff615c484b880d1e2e0f34977873326123b3ca1b93b5269e3b4a984d2ef079a3b9c17d8355261236f48ca851d1da64ed474991652479535e406904103ee421c95950418ffa528c8ca940b100d51a677c880702fe1ff4a51940aa6134bd49775277a4ee4b4c3fc53a5a74a4c22974c663201d343e9e8900ea90f519ca43514d931243aa7e2c7fd2946358c4034e9ba6ee3a6a793c7fd2946) (ReplayFast.packedGroup 6 0x38bca4f93db0fe603e488d93c91d9e3f748b886dd101e083481a93129ab751f46858d5b259a203c10681fd2476487a6adcd0b28fa07f491d93b527b951f66859479100e51f46ad8cff23864ed48de92731b623dca8decd0b100e51f467f91c328f2356c645817f237a079c3fd8e6d1c5a1e6c9ad865b18fa45a436e941e99ff322c67f51c3900e36346c291c31a1631f4a3c8c8b28fa507ca64907d0cc24d6a685c80728fa1ff46858c8b297e4024341880305f22032804c807269e41f463e941ea97f201c3f7934f1b1a3614a5f90089a171ff4672880ca8f3201ca3c87fd269e1fbca518d2c99ff1fac3f18cfea8f32034a3c8d0b27a2201c6c48d8d1bfe361467e817f248653bc40787fb1db6343c8ba93b527224fcc69e4cfda8f2201c3f1817f2486203aa77d23b040e07ac8a95243a476342c4038d851b12083492193911a1e1feaa3ccd0b100e51f46458c7d28f21f8c3f5941ea8f3201c3b18c7d19164f44a3e947929de507c67e83512721342e1e6880ca2eb39b48ba524586364912939c20d220e49cc40753c982fe4f22a3ec8071b123634a3e8d0b040e1fec736820d101e1e846c28edb22d2192469086570ca6197483592551a52515c6ff93a9230e403c8ba8d71276a4ae437e8e391f8248bc05188031dd6448488793c50fed342e685906b9a5251f483582070ffa3394406506b9a5241ac3fe8ce510193f560198fd521e941ae3fd947d041a203c3d0925520d61f1c6c68d891b0a32e483f8d710ff6203c3d087811b8e1b74403506b9a5248ec6908d851b1219a40bf900f03fa0f2c9da914e9a5351f46908d290cd241aca348d330ff6501c88092550abe41fa699cd2920d63484a3e820722031ff43308669211d41aea3e906b0ff6085c103880f0fca1ff2835cd290f563484334865b1b123614736900f22d21bec4034d29a8fa34a43fe820d220e203c8358806a9df38b4a6494ef0ff534a67ef8d291d824402694d4a31d82445c403547d9a4251f469488071a661ff43f7934f28d220348d18da7101e5324330907c9a67201c69993b5269e3dca699cd330ff64ba440393bf02fe46929dfcd5b277e36cc9d351a59a661fec0f39152a5d31d8c0bf8d5b03ce454a699c8071a664ed49a78f729a6720344038d330f3639b46c48d8d1bfe36147cd9059201e4ba46878e390cd2197483e8d5b234a45a44078f730f0a369c77e8367237e025c14e82ed1e0a38ca699c79b1b0a36243fe934f277e19a46994d299a521ff4672880c9a5351f40fe923b02fe454aa3ed47d07961ff4672880ca8fb34846d887fd101a515c6c68d85077e203c40394c91db64d3c33091709b630f344064f738ffa3dcc99a4d219a42203c4068db128fa083467287fc9a17342c3fe547da8fa05fc7e2547d9a4236c4406880f0772451467287fca7d743c4970906314a24fac09e94849b6b38bc846546b9e72518c8da8e87146e5144a218ac720c243847128e8523fe29848c28ac321b6439c86f91a91b1a3614a078f4f21ae42fca358e771442287c6da9467024643b49708a5328fa294269ecd3d1f8306dc7e04d21901a36c469081fd19ca1ff2690cdb1100e34849da934f27b9348661088071a4236c46948ab71e723a4c5d791cd28c646d47438d8d1b0a503c92387fd165e4b54a5187e915a246749b087fb15f2262491091a725a6438c8708e25158e3a148ff8f451c3e2984a049464a48f36246c68dd10fe636144038edb064605fc1e591451fea495410393a90ff639b43d08e5b1e924cf48b49247230e41c468a855b2236196432a87f71d62456439c8d089a5336146c48d2904061ff40bf83230796422c8de8f43201e1fea966cd8d1b0a201c34492cc9e8738bca4f8f42a38752fc8e14db19a4236c49ad93af0fc6201a9d7cd211b62356c598935b275e2bdc7499463236a3a1c3fd880d05f628dca28944320ae3ba4705898925a6389474291ff14c24614564906121c22ebc64587f702fe51fc8d2875f1b123634986924b293651bc56290db21ce437c8d48ee70f36410c91887f318fa39b4a2b8d85281e203c106945f06ce487c8ab8ab7270a30848b593b501a2036c7108d5d267a42dc65d8ad102d200440069415263a04f477d8810a8ff382c4c4923118fa203457b87fb28ae37fc6c28d8d0f0a404c3c091bf100e30843f587e3101e392c6d3829d28fd3ba66d88d211ab64d6c9d787fb101a0bec51b87f728ae3a4c5d791cd1b12518c6ff8d851cb6501c9da949f0fe63ba44c492d31c4a4aac8d2878520261e048df8fbf22262e0c0bf87fb0f362bdca2b8b3128c646d47438d8d1b0a503c6c4915727ee0834a0a880f15a21f8c611913ca5571fec6c48d851cb64ed417d87f728ae05fc3da9157229e4aac4034ee99b1236146908db11ab64d6c9d787fb1cb6534440353af83ce081ca2b817f22a54d6e6ad880d26b6081c0f38f2aa6b751a46ad87fb0f361f04773817f101a36343fd83cd0f3639b43c28d851c96200c95793b52346499c9ad52af901a453c8ab916b24aa3c948c3855f24de4abc8ba4d5b9b1236146ad93af0ff639b43cd8ee928d21e04a0b8785101a0bec77983cd21fe41749ac8e4b203241c47928803212217fc2ae929e9dd31fbc40353afa75e079c0bf94690f0a2034779880721fe4d3c40794c91dce34626d8cdb1165e1ff47498baf239a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fda913c80d079a4ea43fd880d29a2079c91393b51a162014192817f1a314ea640688072752528c3f78d63269e51a471693e7275a46344078fdf26aa0efc3c28d0b100a37fc6d3943b23760a74401934d22163c22716ce6d100e4ea49a78f9b0fe61fbc7168ee7223a51a42af87812946358c685880529a24f043cd83cd22c608d47fa8163021633247588d1b1c9a17240ed948aa2c7201c9d487ef28d21e146c29361269e0f3480f91bf05f61fdc7368f9b0fe644742b4855f2946358c843879b1bfe36248b1935710061b74775880f228e3e242fa9070a7531e6c73687fd16624ea49da90591e8e3e6c71790d71c5a4bbc11992b2a5df51a43c288071b0a363497790a121660d9c4078edb201641f2977d4691b0a382c6c685630f02404c63e92d313121fcca6882fb146e1fdc6108807191629aca07946302fe4bbc17682f31eaa48f4a5d92db101e507c77e92f115ee43ac1b394111e39435ea688a6b28c646d474387fd05f628dca28944327524ed482c8e0b13124b4c7128e8523fe29848c28ac901a2036c7368f9b0fe63d1c71790570fee2cc461088070f36342c5d888051b1a3614a078d8928ae33fc3f587e3101e0c940bf8f7b25de0d9c106911905f22bdc55b90611586438486d90e721be46a486b85450b3a408c98e94150bc2351c7b7858b1df6434485f94531cfa4fac2f190ed28ce39dc9798b79173649ec5d493471bc236e425d8d4f25414faea688a6b25a628dc4c4949b28de2afca318e25236a3a1c9f5527b9a1620143fb8b9b173249ec6f0825f0ca2443c9cf88111bd6204c6a78d4d22954e7e19e813d05e64e7a86bd4d114d6518c8da8e8705f628dca28944325a6389474291ff14c246145648ac321b6439c86f87e3101e08340bf8d0b100a2ec46c68d85281e2b441798f4f21ae51ac85f927b1e1a478474b8ccf21f54ea64038eb7101e1f8c9d44eb78ffa0f041068f72a75336146c688071db61ff49d483cd1ee54d5e73690591f3648f471c8e0b26ad4ea6a3487810f3636146c48d8d040e49549d48eb719715346a6893b51b661ff4a518d2d0fde201a6d9cdb3101a0f346d5820d20a61e14663923b073205fc8a94cc78f3641b2829cd8929a24ed46d98d851a1620144068dab06ce4cb471c90531e920f349c28803041a39b46ff91bf2146022c04b829d203e0bcc17d8e5d1bc61fdc2608cc723c238149ea879b20da34ec3c085631eaa413c1c38f671e4a3a0c76f8f6a9eab201c3f18dbea7ab20341e68dab06ce36cca688d0b100a083440390531b124ed46c2932d1c72428c0458097237e37fc14e8de3198e4e1440193d50fc636fa663c7f3033a004c0e58cc71ea936ae407880d29a24ed440392ef0fc636fa7eac5a70af136fe6c28d8d1b7e201aa68c8071b6639b46ff94d120a61fcc7ea88031b5613046d98e6d29a2414c3f98dff25c61e6c6d685050a12443c7fb906d0f0a1e0440683cd237e3bac8ba8dc1101e43fc10683671b9e0a7467992eb2272392493a51758f3641b440685130a2e45d42b18f609fef1ff48ca934f0fde3fda6d6cdb3101a36b41e683bf1e4e203a6d6cdad1b0a36246c68ce11f56081c92a8cb89f57203417d8dab25c636b46d99469101a37fc73694d120a61fcc3c291bf1f563bae775910d1f863fba7d5cea91ee536b6a2b87ef0fc61ff4407820d1ee54b8e971880d1b5636cc73694d120a61fcc6ff8d0b100a36b47d58299053a378c88687e31b66414c3f98e6d29a237fc68588051b5a3eac14c8fbf014600c475487fd0792203c1068f72a5c736cc73694d11b56203482987f31bfe342c4028dad1f560a6414e8de3221a3efc05180311d521ff41e492e3237636146c48d8d20ee14e4679820d24aa203c9d493330f42483495693e10a9a53c485991871d023e0c2848511264a443c8ba84e50aae4e6a83bcdab1b6639b4a68880d20a61fcc6ff8d0b100a36b47d58299053a378c8868fbf014600c475487fd07924b8c83b87390e663bd40fe8db31cda518499a880f24aa3fc2971c7fd03d64b8a83bcdab1b6639b4a68880d20a61fcc6ff8d0b100a36b47d58299053a378c8868fbf014600c475487fd09824a5c89c81fd101a36ac6d98e6d29a2414c3f98dff1a1620146d68fab05320a746f1910d1f7e028c0188ea90ffa0f248dd8d851b1a51849139335101e49543d08edb241a4ab49d48ef7230e3a0483b94f121664c942728f829b571fdc17d880ca0a748c48294db39b662032a68ce0b29a2460a6d9c7fb1b6636aca3c8207079a3b040f391529d8351e41e694ef1b0a36348ca81e705f60be491387f710064ed42608ec124ce1f02a3cc7fd19c21fbc4034ce18ffa4654a51940b100d499e3a9876124ce4a847724dab82fe3f12836d06d28d136ce3fd8d0b100a37fc6d98dab19c251e40f583c9244e4ed498191830fe638e47058dad20d2200c3d6923ca8f333943fe4ce199c21ff4a519195100e1fbca054ce18ff61e4440783cd1f76338410b83671b56201ca3c87ef1ef551e6403946920ba46ec8b6834527214f5617982ed1bce0f244078367041a4f52829d05322e9342e6859479100e356c406945728fa07f491d817f1e5637c41069247101d356e685947d03fa48ec1e5817f229e4ed46ad91431cda1fec10391529ab751f46858d5b079651e40fe923b02fe453c9da8323100e) (ReplayFast.packedGroup 6 0x20341e48d251bee34ec3c28d0b251e395c2bc859d0ff246fc7df8f1f1bc551b69a7946ca4b7496c40651e5a3ca378a871d34f21c62b1c7a290e721be3a3452f90c915863d3c86890bf28a63ce48d390e1235239fc7438a291482296ca378abf21e643b4a3392f316f25204a4193771e7648aca014ef7a5863b6c9068ebd1ded4e566e894a31c5e20149e8949f0fe64e543c187851be2079c3fd8e450f263b9c32f912d276a4b2c9574df1a94637444068df122a6468c6e892552146537c85983a7297647ba9cacdd10f0a20341e481fd272a37c486594df248a1fec896cd99225a45c46c786dd1eed432e8dd912ca48b37440fe9245219640a2963cf69098e130496350fd8ff61794a0a4d639ba220341e0836728754d3ea518b309ba31ff4a51d4a30fde201a779cf171a4a503aa51d4a3100e3bcc6e8934f1ac643f4406878321820c9490b922726c24f049588da7247a0be440152b19ac60c949588f231bca44746af8f5d0af21fcc94794269b4f20346cc86e50dd23b3c40783bf1b4e0d9c8d982f306aa0a748af8f050712471a9b0d3611312485c9698e751d0e489c610934f21fa3aec6458c7d101a1e0c3c090c12562404c79c87fb15ee4b7c7bb8e251b163a14a078e1f23fe29848c2944d15922b0c83090db21ce434c8c38b2f275a34b495190df15a229ac4079031235250d485d82f905e628dc4018b831d323a6a8c3d0fd20263ce457b93611312485c9698e751d0e1fec96f8e251d0a387c8ff8a61289a461456490611586436c87390d3269e489c6e887831eee36647678d8b281e20346108d631d76322c63e878121823bcc19292b10f0a0bec1e68e4b146e0bcc1aa880317064b6c74c923d26ee39e48c391ab21d2203c8188fe1157e3ca485d8fbb21ba1f048688e1116f62e4473e94c514d6364c77254c5a5be389473c8f0b1cea3a1ca62906321da383c7de90e521de3d3456893392821485e9a790fd0f061fe49e087fb0b961514725907f10063ddc90b923ca7833bcc6e893c1269e358c87e880d0f060c9468c911725aa462c7ef880f29660efc7b482f92586200c91e82fb1dfa4a6c3f980f9206a042c7ed4d199de64f049a78d6321fa203419282fb1c96079c4018d19232a4a3c98192eb0fe638149b791e09a33079c4068ef3269e358c1928d189ba334ec87e4ef3901a201487e87851de6374440783bf1b6a339485990a29b6b43f46e8880f077e20147798da70ff21e046da92b1232a3ccc17c880299cb43f46e8880f077e20147798da70ff233942e587fb14d635141768fc49a8b201c6e8880f21fa43041df9361100a3bcc6d387f919ca17546a285cb15f22b3c8098db5146e4ac481192bf1d0e28a45208e8d14c21feca048ac31e9e43449108e0f165e519ca268ac71e8a439c7088f3921b2434c8d485d718fa3f1ca0f8baf281614fc61082f923e135163fc90fd0f064ac46a2940f09ba15246ac4fc59f8a4ac472585f7100642247234ce59ba2203c1df8fc519ca43f44028ef31b4e4ac43c294a51c960bb485188032166391ca0b87fb03ce3e2410493b5223e42264038f13247a52ec7179088a94b445c40352218ff62be491094a4a82f43f43c0941725f9374640388051de643f43c187851ac64d3c6e887f3210e0f3472594df10061a0c8dc9263211e461c8b8508fa97638bc84751b9a1fa1e141e68e4b1006201477994df269e17642e887f90ff6489c8dc8ff326ca20143418ce5269e37443f990fd1a3247ac8b58e2f29b23cbc35f870aa10f4d3c843919d25aa43f4a6888050ff2489c3fd918d1ac61e0c17c88030d0646e4761908f26ca3494934911d1abe15e26dac2fb1019430640390c10a82342aa6cd34f29b21b946da50c1901a502c17d83cd0fee150486090fd0f0a502ca7b90a326a6407c9ac87fb03ce4d3c7e28e4b069634644018ea909821d6c7fc923d22220fa494f8d81211235ec7ba50fda8d233944064d0b901a0bec3fb54899f3a522292cc7fb101e49643c98d609b831e4c6e051878ff617443c990759db61b9483a8e5a9ac3362c6b052b1901a0bec3fb5205a40a1fe286ad0d521bd3f36a289443158e3d1486d8ad11586408c8648a291f99467e2ce919f252d48169138de49d673eec7594fc582fe3f12a1ac2fb101940f6969903d0ff153463fe91952946502a913c80d244e33943fe81fd29a24ed495254d1a9a2200c4069435244e33943fe81fd1b7e48f440792051e555346406922719ca1ff41e494d12562461c0fe8d0b100a0cbc6c28d8921fa43ac8a994ef24de059c92a87fb101e345499650eb901a489c672817f0ff9461e406922719ca1ff40fe93b5254949be91383bd041a451287ece2f009e43f491c5435a8ae53446858805244e0cbc403880d286a1ff40fe817f1be253bc8a287fb041a49547368f49101e38bc3d0816724de461aa1ad435244d464e8c9941121d5489e91387fd1b9e1fbc4034dcf9b9e342c40294d123820c9491387fd2946201c6b193a90ff64f04a59934f18422cbc57c880d210e2adca3191b51d0e4d844c492d31c4a3a1470f91ff14c250245618a6b2442296ca378abf21ba434485f90e320ae2b1c83090e121b6439c86f91a918fa322c5d88d8d1b0a503c97090ed28ce38b4a0f928321720bb47cd8e649c5b20346df82f910054706913880d0ffa201c9a791c105f6)) (q (ReplayFast.packedGroup 6 0x528c7bd5119a2323742701d4a31c05454ea519152a7034e046e853f5a7ea37428a2d1451ba14766a5191d8a6974d2c6e84e439c863742863c17f1ba1529e9a794a6a433528c90c541f98fa507aa33d34f28cd3d467a88dd0a52b4a546e853dda9464f729fdd34f27f548d691a8dd0a66f4cdc6e84e91a69e3a4269fcd3f1ba133ae6758dd09f273e4c6e84f379e6e374292ad2551ba14556a519154a50f4a1c6e852b3a9464aca90fd4a3243d441e8838dd0a1ff43fc6e850bb98fa42ea845d4a321153cd679a8dd0a1e305fc6e84f5b9eb6374286ec2111ba139761048dd09d6f05fc6e8544d81b6374274cc0d11ba149ae4308dd0a5d7079c6e84e6783ee374279fc2071ba142fe1068dd0a1a3528c8a9514fa946453a86fc1fd1ba1439e4038f9d1f6153560fe8dd0a0270d7c4064eef86ba2032718cdd1078220326cfc36710194e869d08dd0a2ef0bb44064e8985f620327b2cf651ba13e5e14e880c9d0f0a7c4064cd785e62032a4fd49f19ad4386176880ca91352244035061a69e418487050bda69e42f487051a7a69e469c87051b5a36a3a1a86ad34f21a953069a794c0a9274d3ca495477a69e51da7d6c7eb28d14ad698392b51f595226a4487e71b7d3b8e8a08f491e2e3b8c7cb8f22a19b201c34690cd1d114cb63fc859d265612ec2648807230615143f594691a721e0c26f932d22ee367c7184d879b0e342c2ce8eee9b0f13046854fd598fa203c8189205191642ec713934f1a761fec3fc85451a163f547258b83100613046c3940f13124b7c8da8e87204628a42ce8af720263ce456791a721c24b949c994d5158e3d1487390df2352297c51b8a41230a2b0c7a790d1217e514c73e8f3f1cda3934733851525d53cfe9a787fb25be46d474387f91a16408c5148a41159e2bdc93b8f3f1c4a4ddc73c926b1f7950d66e8934f1a161e0c3c08d3b0ff64b7c8da8e8715ee203c40690131e721e149138367286a358c87f820d24ee28dc610880317060bcca288e9924b60a7451493d7148229848c2944d15922b0c83090db21c2439c86f91a91d6e4e4c72e89891c4a39e48748abf02fe43749c890d11eee4c0c85f937728a62ddc751946721da43c48639411220a431272ec0931cba3f5275bcdd129464d3c79c8af70ff64b7c8da8e87146e51446858e9914522904530944d230a2b2483090e11586436c87390df23520a749eb922724ee0834535817f1d6e4b6c9c880991eee26249bb8e251ede2dec97090d1172243b485f8e7d2059521e9a78af71e72469c8708d0b0ff64b7c8da8e871f9a439c86f91a928a639f45be90e9157e43cc8769487270d3c4e6e88ec52946374463e934f23764ed47898805064a201c92f916d277205fc6858c21228a454c1aa8c8b28d207dc0f390130ff62bdc40687810f064b7c17d82f3053a02640458a37207a26246c2880f283e51249a6833327ae3abc8f38fbb26721f048c98a6b0a42506c97a4d85900e3d546c251b7a94642cc3fd87852876200c8db8f73276a201c7aa87e3247a368c79187831cb546de8598785101a46dca1d88031ba2201c3f182f302fe49543fd87930f021e0c6c48d611c324aec3fc8ecf1d9608341aa91f71fb146de3f08785216646dc9da90a0a36f3744a518785216650ec40187fb0f263dcc92a87831b1235848db54319ba24d3c811880d21c62b3ca1890ff053a02647e7914ca40b528c40692050ff607cc7958dd1101a342c6cc859d240a1fec95283cd1a7649541038209101e3cbca09907b1d5a3af43db8d529b33528c6e892050ff607cc40687f9040e3caa902d4a31ba21edc3c19205101e4a947258803101a0f3491e8d991cb6158c978817f03fa454a6cccdd11c96200c68588070f6e48f4407880d079a1e146d18da50dd2366437186e70d1e3dfc1b38fe1041a46441c983451ed93dfe3fc85450b3a3dfc8bb84dd242a3dd48a15205a54a392c40187830f6e201c6df923d1b0b1b947bb4fd59c163f52952c80d276a3744a5181fd254936266c48d85244e43f43fc4f2f9ba220341e68f2ea36f46dc4034f2f9e5e201a7ecd0151fb238646d192049e5f1e0c79787e31db64104725923d100541068208f2f0f064fcc77c87851c4e342c2608e811c96428c80f880321664fe43fc8fb3252e1dbc6e98ddd0eda0fa469853f99ba2528c9da8edb0fc64fe47b950419ba2528c797878327e63be43c28e271a16130476d87e320824ed472590a3203e200c859919f0ff24fe47b9519f9a763ecc8cf878f23be1f7a820c7831db61f8c725923d10053be63c18edb0fc63be4725923d10053be66e88ef90f061e149da90a32722410485983a724aa49629f9cf2f0f0646ec3f1880d1db64fcc402916f1f0e4f447c083251ba23b3c0bf8354a7a3528c6e8880d23763cbc3f18783241a3b6c9da93d102fe3b4a9e8d4a31ba24ed49e892551ee54f46a5187fb0f261f7c7ec8e191d6e1fe270cc78921f93e1e68587e31f0e1d6c29d880d203e0be470c4f2f9e5e4f4479692cb25861fec2a787930a324622961d4a31ba24ed40bf8ed29b0f361c2ce92c29e5b528c6e88d871b16363479793d1276a3cb43fd817f1da54f466e883cd10193f562608fd49e5f34946c38d8b1cb61fec79788070fc6528c6e881e725653cbe6c68d8b1e5e4f444028d251b0e396c3fd91831abe4c0c3f98dd103e6) (ReplayFast.packedGroup 6 0x48c64038c21235a1fdc99c87f91b3e38c485f922715a24b7c8da8a3728a2131c9189307241648a495a898900ea4b4c9c28e2526f6200c5c18e851a2e29848c292c521b647fc7a790d523523adc7bd914515ee51a4a3b938f226e33fca298bb123064c0c7bb8e7d0b6629ac9bb8a531d2142867d68785214147fe8ff90bca1b747fc86d4d3b9a763bda7e6d1ff1f9950c68ff9430a56b34ec95a5487a3fe521a871d1ff21c53ce679c9060a34f3ce48d34d839a76360a9a7d1ff269d4b868ff92e0a9d334eca744cf99a7633e2905cd3b24154c1e69d9306a7ff47fc9ff54a7a3fe529a9c1cd3b27054cbe69d932ea0f734ec83d53fba3fe4fea748d1ff1d2141ce69d9072a67334ec99c4da59a7615da80ad1ff157d4b168ff8ac29c3347fc56350fd8ff2151440793b70bca1e4ca3487830f0243f470c92c5202a36948be53ef900e46ec74393ee9c931f8ca3452299a7634949144d879a76361a8b9d0bf0ff245cc2ce8d0aa2e74bc46ce91729e733ce48ffcd3b156d345e68b91ff0ff138067008e48a17b3ce48d390bd21b62be269dcd3b0f0a4e64a349013101e1f8c40350139d6e404c6ff8e672742342c8a790d124324ed43fc8f791f6a535c402859d264d535e9d094d71a16399c90c87f91a764e643c28f9521461fca7bcd3a11a16399c90c87f91a764e643c290a31c5e4e847bc8af721163a2451b90131e3646d4a2894d714d6510c82b91a70ff6342c73392190ff2408c5148a4114c246145648f45298246a469d87852732201ca348cff1842434486e914f289a3a649da92611bfe3bbc3f9806d020e3e5488c8805175e3b9c18c87bf1ee239e48748ac51e9e418c879946d17362e641318261102200aca4f91771bcd418e56090630b3a3c2c9938a530b72460a7b8d0172822533c6f354d7a7423de43fd8e6724321fe4a6b90d0a02734ec80993990f0a51a473393a11a1606bc0d388070fc6203c7b8859d21461fcc878854528be49549c08e431d6e3cdca6b8f51100a4c34993857b230613246938ed722f23ddc9c288031f3a350a993d2f11e46367499393851005535e9d088071cce3cdc2a28d3b27321e14a3487e3101e390c9c092551a16428c2ce84c129ae33ac94a8dd52656137426c91fd249e16e46aa92f11e4614a46ce853922e6408480d867d25fd517e69d93990f0a51a440387e328be203a878d3a11a761e149cc90f10ff5428e85190f10ff53dc63fc910b1ee1428e26392312145436e96f91b521b63f345638a6b272638aa878d37f28d134ee73393a11a1634ec40390f10fe648c4263915d28d237443fc937f0b3a4cac3fd515d9a16457487887f3098e48c44038d3b1cce4e846b691370f5a431c8688f371c06441c7cd923d034a1fe42ce932b263e47646af938a9adb3adc87887f322ba35b468591bf0b3a131c918932b0ff6391c40290931f6a4b1c7338d7525f24c040848d46a37f342c8ae90f11c8e20141978e6727421fe48df8fb1101e34fc1be91669f631fcc9188d6d258e399c9d08fb11d6e43427d8d227100e495479f8d611f3a3ec26b6ce67276a4f72963c7f31cce4c0c9da93dca1e343c44038d3b28d21f8c407806d22ba399c9d08d0b020e3adca2f8dd1258e06c479b92550ff23b9c1928319063e35b42ce87bf100a4e8c721928726f2335476b93371c354b1e87888071a7651a43f1880f00da457473393a11a16041c75b945f1ba24dfc0d88f3724aa1fe43fd8d6d0b3a4b1c402868326f24c3498d8ed71dc645ea963cd0b1a76399c40390f11ba21fe42ce8fad274251a49bf87fb1d6e3cdc036810703621f8c407945f1ea2013c9638cd71baa05bc9958e7119aa4bc4a469026a1e33adc878907f101e4e844038e671e6e43448788f2500da34ec8ae8d0b020e0c8c0d8839f1ada1f8c7aa923d0dca3c8c846857b267616747ad87f90a4e441c3e350f1900e399c9d0856b21e23cdc1918ea0a0ff01b4403915d1cce4e84685810727ba3adca2f8f7b03624ed490c92550ff635b43fc907f0b3a4cac7918d2525e21afc8bc8ffd22e6137426c901b1ba9351e8bb8de69e4b399c0368107036235b47dd880722ba4e847448d0b27ba0c8c75b93b521a249540e8917f1ac23c943fd8d471cda47f47388ffd0982146428485050a1614548a0910f02de1594791804f208a20141f98f5f22a13ff673393a11d6e43449ee93b5020e3e547ad88051c5e439c9939141101e15949784d3f8ff242fc69f50a38b3a4caa8aece4b1005422e845915d101e1e149cc94690fc6201a845cacf15a2399c9d08d0b1d6e453c868908b037606cc3fd90a3012a06c42a28d3b0b3a041c7fe515d959e42fca2f5449a892457283ac7fb0f264ed440387e3247a1f4c83a4d3f8ff234fc6cf91e49da751a445990c49ba351a49c094571d6e43429bfcf7b26fd4f7e6fd93dea52b1fe468584c10b3a15ec99bd1791e4550fe9da90a0a67f52048769466a99b2944a66933ea85f5144a17943ea9df3d94a7751d98ff607cc8ec814d266d3dc66cf90bf1f513ec67d88805100e3d948a08f711c5e1a3494a4e59a17e367c72c506da0da37429e4d3c91ba1528e6e894a31da54d3e9a79192a5e34bc46e8545f9ba2528ca2f4f73a9463dca6cecd9d1ba143168368dd0a9af535c6e84dd59baa3742a77d4ef1ba13b167628dd09ef3528c7bc4f7b9ba2))) (q (q (ReplayFast.packedGroup 6 0x48f2914d37f276a3b1440788071c9246b43fb922929124e843c98f550fc6439c7ce916d1f0a3fb490687c7100a483c37286ef26ba3c5c9329109269642343f993a50c6618d47178fc9073a4f24729851d22714dfe9bf8ec5101e201c3f193f527ba51a29bfd37f1d8a203c3c193a11ee646dc92a9259100d4dfe9bf8f3f25d645529bfcec5101e4dfca2b914f21be43f43f18806a8af3b14a2b8f6521f9453e75b914ea6ff4bac9ee92eb2566515c9bf4ec59a16201c7628d9f25be42fc7188e4b10063adc7bd8f73228a322c3c19075206250d485d52dfa5be46d46cf8e89146e51447628785100e38c4725880318424ce43f987f9159e15148118a29148229848c292c521b647fc7a790d523523adc7bd8af728ee41cc53592050f063e4c6458e431ee64e4483a9031283e42ec6c5940f290e39e480b90b728a6335c96d5453a81e514c7188f7b15ee3a2451b9023145229047258a5b28de405487990ed28ce2de492d8ea31c0a3794a538d731c99362e6c58d8d1eed496e7188f7b15ee392c5c1880324b6503ca18941119ae4e8a721d3390fe63b147188d9f0ff215147bd9073240a3e4c645878314d62b3c96f91b51d1228dca289023145229045309185258a3d3c57b947723fe436c86a91a90b3a392c5c188031842495472192771b763b5c76c937522f242cc8db90111bca4174a0f89891bee3e5c66b917729364b5c96d91a69b77495457b85451706200c61088071b764a1ca3a941522fe358452d93771bb2503ca378b770f8240545c68cff21e64cfa7c9c7831d6e1fe42ce90df228a1ec492a8f9322fe401476b52058f023b12839cec50f021fe426090731e2e367c7628e31100e3dec2a28c21240a3f546e0851b276d41ce2ce90729b3f367c72588029b3f3b146cf87b71c62201c86f8d25219a431c79a4d9f9a4a3b144038e310f0a367c83d8f73276a4284859932ca0f73b143c288071c62367c3fc87eb0f0234942ce907b1a72137c2a287831cba3e4c91a8fbb0f2642cc82e8f9727de0d1ca244d9f9c6242fc6cf943f1ee534967628e310f0a34943fc90bf1ac643fc7b9880323764ed49dc4d259e2e3b144038e311d6e3dec72588030d1a349486f91451e6a1ec492a9173282934967188e4b10061a342b4855f1e2e349480f87810fd64bc49c894370f821d3c3be8e271f654bc678b90bf1c863c8c3fc859d24aa39749788d9d1dc23b5c6ef8d1d22da22b48b94ec5900e3b1496987f91b0e437c2ce85451b4a53a475b934b0646487c79a8805238a3d249934d879d8a201c96987f90b3a15146d28f691b0e53a499c87f31d6e3dec7d68e4329aa3cd47a8932710093eb64038ec525a61fe42ce8d8714d615147d68c8b28d21f8c81890bb1b064cbc6ff9277260d4cbe4038ec525a61fe49978d871ee64b7c99c87f318422b3c811859d29d238e47798a6b0a8a36942648fad28ba3dec64594690fc640c485d8af7236a4b945148e89146e29045309185258a3d3ca3b8e8701123adc9c88f69270626246c18e251c6e531c9a2879b1c9a4cf43df8dd92256092412892db294d389656791b50ff23dec8118a291d1228dc5208e251cf24e14a434e87a36a28a47448a37148226244b78e251cf2521c74393eca5a74b4c85f922724523084403933925be46d47b98e99289a367ca78889b0b3a169c56889891c4a3a1468b942f14c246149628f4f20da322c7d694691ba21f8c744926b25d640c49c28a3715ee42ec4018b8321b647fca6094772352514c73e926122164ad47d48f571de63c8c6688dfd26ee3ef4a3390ed21e640548748e792186288488281230242378ca428f97067643fc7d2919119be3cc2885cd9f270a2e0c40192eb15ee3a2485f8f73244e01d404580890106442c9bd90ff1f4a37ec674905b1bca4ddc7de946721da43cc80a946f14d6057c0b0912aa4c3201c8368dd125d62bdc7448a3724d651a43f1945d29e2169c4c4859d217e367c7b9944d25a6308499c87f325be498472c808b0112020c7d28cd31a2203e49a78a6b02c205547698e6121f60cec00790469cb33ea47ab8cd119ae334a836d0bf1d6e4512a78c8072452489ca788f9d270a200aa78c807217e53c47d68eb7228953c685f8d9f1ee64ed474493851d6e200c8a294f114d613048368ed31b4a1e642db83331cb2450c700851f253d53c685f8eb7228a322ca3488070fc640c485d945d1ef62bdc7448a372452489c6cf8f73276a4b4c610933925be4c1ca78854521f247d403a807d011626249bd90ff1f4a533c9a78f1d19a63cc49ef8de2a60f4b7c8da8e89146e51447bd8af7270a2e0c4018c21260e36947058ef31e4613244c493771c4a3a1468b8a61230a4b147e68cd725b53f367448a371f9a5304a2894431c323ce48d48b7b172239f474292e127fe524c87694671f79517667f9468a9ab49543fc85451e2e3694a6a84c91c86517477087bf1da245fa8d3caf7234e46a4871946f216e504480a8de721e63814876946725e652049cb93771bd235cc9264ed39da63acc8625339a35a1fdc99c87f9217e38c491893b51ee548c68d687f726721fe4918878521fe46ec4038d9f1c6250ec80f91491762200c7cb92d319ae2e0c8708c21217e489c51b92df1ee63adc7bd808b0132451457b8fa9131253343c087831e264c0c7bb92dd27ae33fc535937727f5) (ReplayFast.packedGroup 2 0x4e869bf93a11d6e528a7bdd37f1ef61ec43d492eb25653dee75b93a11ef63cfc3fc4f7b9ef6203c3f1937f2742342c975915324aa16747bd880f1a763da426384c10ad21fcc91c8f5127293cfe9bf8f3f25d6454a7bdd37f27423dea9bfc7fb26fe4e14401537fa6fe4ed491488071d8a203c3f187831b0a)) (q (ReplayFast.packedGroup 1 0x3dee7bd91ad1c92201a8d6cf7b26fe4bac8d687f71d6e53bc3fc859d27424ed440383231c96200c3f18dbf247a1b947918cf89ef71e0c4038f7b276a) (ReplayFast.packedGroup 0 0x137f1ef6203c72e92eb243d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000102000000000000000020201000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000102000000000000000020201000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000102000000000000000020201000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 96, 105, 113, 181, 188, 220, 248, 253] 0x2100000010000000102000000000000000020201000000000100200002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 52 ≠ false
    have hv : Q7.OrbitH7.ext p d 52 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
