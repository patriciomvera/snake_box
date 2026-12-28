import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6b056)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1161bf)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f470881)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456891) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x10a177) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1be35c4f897)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc53897)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11718d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10a169) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x11518f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec4f89b)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2cc53897)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x73066)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x115195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a23346284d)) (.fork (leaf 0xea1cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x106151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842e859) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1762b45582b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14227c4e89b)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a819) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a631461883)) (.fork (leaf 0xd618c2582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x104177) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1181dd)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d4568a5)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc59897)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x72064)) (.fork (leaf 0x17a2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x118a2f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1161ef)) (.fork (leaf 0x14227c4e899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x10c177) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1101a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc5582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1161b1) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1141dd)) (.fork (leaf 0x11718f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f636c5d89b)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7506a)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544a855)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21e42c855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f879) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec4e89b)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x10815f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1622b45288d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11862308d3e8acb118469e455188c234ea2a1c4611a7114b62308d368a37002c697451988fe335a28bc47f19a9145623f8cd28a2711fc668450988c632d2237c46f194913ee2378ca288eb11d464b448388ea325221fcc87090610fc63c44f7890631d227acb2d0c4113ce59885f289d32cb42ea415996560562030cb2f00c10d161a288df1685132e1b584da899319a457e887a898f1b0c3628b54897f2d0c46c8a75149112b646c8a751211043e0878b348957392c0008e4c895307e459c4481811e0212024c3a100920ea223bc75317be1d42236ccad195e027630f809d167d11ae31a8b4088c334cc1de8d3482ef35446a98175967205d40bb8b3b0e222d1221bcd411726350a21acd6d1ade06be0d78b388867357c1e28d60819b19740668b3c81fb347c68e8cf1171633ca079cd0701e63422005c00b1a32341c6848425001611e423f8d1901fa331c66b8ce9001611fc2318d1901fa346c67f8d0119e233cc6728cd509523312212ccdb1712337207ecd091a0e32f45bf8cbe801712ac07e847f19b211e46658477197611bc6558435086610dc230846b084a002c7f68feb1875002e0058c48884b109462b446b88d63182230c46118dd10de21b8c7e886710cc647443588da327207ec47f08f2118c237847519da33bc66d8cdd19ae331c6648cbd197e32dc6528c9701fa10fc21a8c7718f231cc63381a118c903f66438c81190603f424044ab88fe11e42318d031a0a33c4679849119d2335c66484a9996a32b45bc8cae892333cc6788cdb170a3372241c48318c60ed46324483886a319a240c69b166911fe66683c1199d11e623184771971118e23c847f08c610fc21a8c891916320c63b8c7918e6319c0ce8c6488ff11d464c447988de329a23bc47708ea11b464d447788de32a223acc910006324a237cc9f076e3282236c43308c63232219c437086631f221bc461086e31b2230c46b08c2317a235c46b08da3fac7f48c3888db002c623446b884a3152231c433087e31ea219c437086631aa21bc461086e3172230c46108c63fa47f38c3688c7002c6224461884a314a21fc433086a31a2219c4370866316a21bc437087e3f9c7f28c34887f002c6214437884a314221ac43318b210d421b8fe31fc230c221bc00b187d10d62128c4c886710cc21a8fe51fc630ca21ac00b188110ce6278425965e312a005cb2b187900260048bdd00150fee0048bdb00150fde0048bd900150fd60048bd700150fc60048bcb0015001e0048bb9001500160028b65000d0f160028b63000d0f060028b61000d000e0028b5f000d00060008b5d00050ef60008b5b00050ede0008b5900050ed60008b5700050ec65988b2d16a10e665978b2b169d0e4e5968b3116990e165958b2f16950e0e0058b2300110d9e0058b2100110d960058b1f00110d8e0058b1d00110d8658c800a86bf2c5c005435d962a002a1adcb1300150d66585800a86af2c240054355960e002a1a9caf500150d46579800a869f2afc005433d957a002a19bcab900150cbe55b800a865b289c005432b9446002a194ca2100150c9e50f800a864b241400343239206001a190c901000d0c3e47f8006861323f4003430391f6001a180c8f7000d0bfe469800285f3233400142f39192002a176c8c700150b86462800a85971c8c00342c78e42001a15fc71f000d0aae38e8006854f1c6c003427f8e2e001a13dc715000d09ae389800684b31b8400142298dbe000a113c6dd0005089632380068447191400342218c86001a0fbc641000d07d631f800683e718f400341f18c76001a0f7c639000d07b6309800283d7183c00341e98c1a001a0ecc60b000d075e304800683ab181c00341d38c0a001a0e8c603000d070e3008006838317fc00341bf8bfa001a0dec5b7000506e62da8002834b16cc00141a18b62000a0cec5af0005066600385ad0009063600385ab0009062e00385a90009062600385a70009061e00385a50009061600385a30009060e00185a100010606001859d000105fe001859b000105f60018599000105ee0048597001505e62c8800882d7163400441658af200220afc577001105562ba800882a3146c004414f8a32002209ec515001104ee2898008827310dc0044137886a002209ac433001104261b28004820b0d8c002410186c2001207dc35f000903e61ae800481ef0d6c00240f586b20012073c357000903861aa800481bf0d4c00240dd8656000206dc32900010366193800081af0c8c00440d5831a0012069c18b000903460c480048173061c00240b7830a001205ac183000902ce0c08004816305f400240af82720002056c137000102ae09a8000815302e40024083816e0012040c0b5000901fe059800480fb02c4002407b815e001203cc0ad000901d6055800480e702a4002407181060002037c081000101b603f800080d701f4000406980f60002033c0790001019603a800480b301cc002404b80e20012024c06f000900ce0368004806301ac002402f80ce0012016c065000900ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1df644188708a032a9c2808b448ef705cc24a469387522da41d24675815a02ac25445ef86820ffa02fc05f0bde2cd231bc4ff09a108061008b388b770c444538b39166a143402e84a88b5f05bc59c44d189b22f0c268451b96860d042aa84688a2f26fc4dd8b548a1316bc5a440ed966603b45b480e889232d0c1a0854708d10c7e59e819f05c60b6218bc507032e1372188c311062e0c7c59c431791662cd2188cb3d06220c5c59d88bb166911fe126824b070911e631986a488c718dc5a44461833e0b4a21bc41313862cfa219cb43088613842344177876a16ea079cb3b0e06209440c40f1931e262c1c940cf984e277a005c4370ef610cc0bb846f1a9e118428b85090016118c23c847f1a5e34746988cdb092203c466e8cdb1a3e34746568caf019e19d459940f1996a33240798cdd19b6347c68e8cbd197e03c43498b3481e7335c6628cd519d633fc0798d148a131424672851b01fa33ea28bc51b01fa145c67f8d17001634c23bdc4351af110de6c68d8b0ef635ec21b477b88de352c2bb858d0acb10d46bb446f8aca1dec28a8d1708de145c680477b9a5a14546888d071a1234ac68f8b8d1a3914562378cfd19f6124423ac43f19c111be21f850919cd10fe28a877b0efa11bc23a8779087d1df62368cb28ef71dac66147798ef22cd464085ef19051de6640805f19051dde71e80071c7d1dd673b80051cf11dce74289191d0d1c1679687051e55155e2ab8b431f1a2a6c7c745579f1a13947c7454f8aae3ebc2a78fac8aaf2d0c2ab8faf0a963eb22abc55716911cd67e783fb1fa114667eb80091fb1145e2848ceb0a321dac23c8cc68a13145c39a846d0a111cd63b58cc488db32b42368b33013632ba21acd6d086a2cf439a8d6e8ee32d0473488f51cd51dbe04b8093167e279c599428f851e2cea3b6cb39041601442e242bb9be60aec6fa476b997a029c65f47699a3a347c36b86d1076107f675a8ec71d923aec75e8eaf178e3a9a0fcc5c30d0d02c659c81f9016207f23b3c3b107820e623b2c9170c011d8e2e487548ebf25ac3af47618c321fca3afc97107611d765a183250612291a325c64b0b8616ea3adc175014e204c14747599686292460c8a4a8e8f1d0c41f85fc8e87210442285b68e830f841eb83988e77010c1f083a2852f0a5c59d4739815201fc13944cb968e13f4265454b8a961cde2a78b428a7314e45a444b59686001454584b4835f06bc39a8b3c8a9f2b3c2a78b488e5f2cd4354871b0e5b1ad41d8472b845a08bc1c24729875201245a1847108d2041405c83988e4b137c2738b528d1b1a34599472396f609da390c29d029a09e20b8c171051d1276117808480bf017c59c449b893612741cc471f818a031c1c2471d88ba116c1c2471b966a1aa40f786a48e3316741d14717948a2d0a38ac29f07311b5604c80e48da71b4c36a8b548d9b29dc5398a7114ea0ec436686cf16a91c4e7b98a791ee91c461398b7504ed13962728b468ba72cf418981930ba51c3e5008a1116a91c363d887ad16a91c2e3d787b516a917c64d085f08e0f24441c945579f5a3ebc2ab8ad1167d1c165078b408e03222c43846ff93a627341d8450b9672173428586fb972e07fa37cc83716a91b8e6d48dbe8dc337cc1518df48dbf2d1c22784fd0d011b765a3844f0d8b13fc340463f93da18fa169c2d316791b0e59c82031732171234dca67183a29aa113c229044d1a3e59a831302251a2e37686e48d072d1c2688bcf09a91a062688b468cfb3e741fa8f9e8cef2cf418586028cbf110c29e465d9ee63dd45408a83076111ae0898b34814f029c2358b348cab3b5c77446479e6e0fc479c463d9f7218f2322cbc90a75190e40f8b3a8c83110c29a42bf857e182c31a463f8cb62bf448689de8c1b18347e1463d8c1a3f0231dca7314e22d5231cc64f0d1118de29e8baf0a6518d65348b4485ab2cf416a8bad05a11886412881e854f1d3c153874c857f0b2c15f874a8c3f153411885388c272ce428385c48c233dcc24f8f748aaf3eb42ab8fae8c1f273c5aa460d9f7a0fdc7df46058c0a2cd2305c26b04f61d2a304c9ed0c01181e4398c1510f118163528bf50d4d180e59e824505a1089e113874c8407080c59c46018c9e17fe50989de8bfb258c4b28b548be7255461089528bdb2ccc44585ec85a30b4459e45f1933e0e4a0abc1570df22d0a053c0a7167618dc5a045378a6e2d222f6cb3313da196c34345eb8876135a2f3c36d06d20e122f2c3b10b6e239c4ad45e1967205cc27f84a88b4f0dc42d345dd82e612322eccb3b02ce0a5a2eac70907250b6e11582da849f0ef4122824f16761c2437245d385b62ed416a45cd954e17160fe8b388b8320f42db45b992ae30744ad45b792ce25841d845b585fe0e4c51d8a39145e2d245a185470a6916ce3458b328b63113c2d7c5630a6516b64ff8a0b16a9159e2b38af1167516ae4de89c1076116a63478b328b4f0dbc1c245a59676158c2d0c0a5051d117e2278b450886117c5a18ad90b41168e08a81170731168646d8a75148d167e1f683eb070916761e483cf0731166e7ef8fee895712ac72b4599895639522cbc4ab1ca5164e2558e508b2312ac7274433886635aa2c6c4331ad1160e2198d668af710cc6b245798866358a0bbc1771ab915de0bb8d5a8aeb05dc6ac457382ee355a2b8c1771aa9)) (q (ReplayFast.packedGroup 6 0x23c1218084885b1fe421645f987c225bc4bb83d70ecd17de46185fa8ba328742fc458b943a18922c4cab111c515be58286da8adb2c142fb451196061ee2218cb0313050fa621883e887cf14441f344b78ade12da2abc58b0ad9056e2c4815a887f10fc4274483887e3434241867d1a4914b621f852d0ba2343a2a7c5570a9d1e262ab87888e0b1c143c448c59ee23e0245fcf6f1f0122f67b88f7e91773dbc7bf48b79e9a3d7a45acf4d1eb922ce78d8596915f3bf478748ad9df63c3a455cefd1e19229677d8f0c91473b5c775489d9db23ba244bceb71d95222675c8eca90f33ae476648778b063a8a255ce1b095521d670e84aa90e737c470248719bde3812437cdf11c0d219e6e38dd88017002c6db4851801636d2427cd0d0a5910fe427843f19c5213e66f8cf88a333f1c28c458d9f8a14622bbcfc71f9515967e28fca884b10946cf44f7884a3672005c42500163682237c4f71b09109642785650b1a15dc212846f1a99213e27b8d888f2f13dc6c345199f921462306cfbb0c19153e7d5854e8f133ea42a747759f4e1e5a2abcf8b0aad1c167c485568b333e142cc45979e52165a2c9cf270b25191e79286470e0a3cc2323c6471e79160e73385828af739942bd45759cc615d23b9ce5f0ae51dc62c887730eea39743b88e6c8eeb1dd473d47738ee63a22255ce2d0955150e71585428a2738a428947779c4a13ea2c8c84d0b221ddc71187891c651dde3bb8e40909b383441ecdf7106f37843bccdcb0ed736f439acda70af3364c2b8c4351afd14b66918482886b19f421a85790ae23514690852c886b10d46b8467d9a16174666f8cf488db31cc236459b98e211b228cc59b0a321cd47ea45198a323f722cdc59b0ba21cd47e945d18a323f6a2abc5d11f36155c7c945d18cfa3e8a2ccc5991f32155c7c845998cfa3e822cbc5970e0a3cd22cbc6471e81164e2c987051e65164e3238f3e8b07160c2c987711ce9164e3ba8e828b071dcc748457b8af6160c3b88e728b071dd4740457b8ee63a3a2bac5750af61dc4738457b8eea39fa2bac7731d1915ce2b985750ee239ba2bac7751cf915ce3b98e8a895712ac2b987891c7515ce3bb8e488a8716642a187891c71150e3bb8e468a27165c28987891c6d144e3bb8e4489f7164c27d87891c6913ee3bb8e4289ef13dc2c184251a9215d227bc4351ae9120e241857b0ae6150c6a34483886a35ca236c5130ed611b427d848309ee1de222ac5d1008e2cca224c455168a11245188b4290633e542808f968ffb3c8478f87fd1e3e108c79047fd93d22cfa3fcca1716810ba617282e903f112761db80a5093904fe1de81a902da04fa391cb450ffa1fe4531408d876e02340424441877a11040a4813e8e430edc05e80a501091b4e14e814d0e461c8232fcb490a8e197a325c3b50c951a2e1de868a8d9b29c453986d30d99208618888be903f2cf417282da895b001425645b18b622d22268c4d1168d044e59a804b005e044a344cb330d122fb42d442d7967a0b4c5d082d68c0f181c59e40bb878202ea29dc53b169114ce2998b488a7b14f45a4448d891a2d1240ec81d1675206640c8b3a9037206c59d4817902e2cea003c00711950ffe1ff8b3e902b291c5a1481394ca2d12400ca6d16891fd65338b4487ef0fdc57b47ef800a24223f6ca631689163e5358b4487f70fec2c740e981d22cca343c68716651f9e3448b328fcb21d459e47e390e22cf2324c3c10c911f764dc8b408663000419847db87e228a2234c46916851f661de813e87fb0ff459f440188022cfa201c403167d101e2038b3e88730fc421c4405880a2cfa393c3c50e4d14761db808481c7038c59940e581ca2cca075c0eb166500d61da803483ff07fc59c447188e22d0a233c4671685123e2478b44892f125c5a24495892a2d12249c4931689063e1e2818e87eb0fd428e41fb83f62ce203bc00300ed136626c8b4689a7134c5a344d789ae2d1a26ac4d5168d1b961de86e485230a4459d429385262cea14ac2951675136e26d8b468faf29245a147d594962d0a3e5ca4d16851f0e1fd8b108f832b245a4400980122c6a3d8c87716791e965218b42821b043459a410b82162cd229ac53516911e5616b8b3c85b30b6459e46ab8d562cd2357c6af16691a963528b348d5b1ab459a46a78d4e2cd2354c879167916563548b348aa321cc59e44a390de2cf2250c0090b2911d625084a316a510962a884251a4e34a468f8d1d01fa1e542128d2701fa347468f8d290d762cd46848d0d19ee11d466d80cd19b91e56599811d166a341c6868cf708ea145666d866d19b910963ca85151a12341c21285151a0e1ec43ca87a508ea33e466f85130ed611b427d84830ef213dc6388b6b18e51ec628a8d070f2a2ccc6798cf70f4a11d2212ccf119ee109423a47a599b6030c66e47a3861a0b723d0ceff0dfe3c023cfc37306ea0e123cecb39035205b4254479b9672059c10382028f33111c1c2411182222cd23bcc7791909145628a8d108a9f153c7d947978a9e3ec23cac5151a2511b62368cb08ed71dac66047939d760f4475e47919be620ac6fa478f9dfe270c780478d9be620c46fa40f7874203dc1d1478b800a0e623c4ce31062238ba3c3ce011c0637cc6fa8de7176e377a3c2cebb12d23af23c1c81516751e0659980e51702038a3bfc66910dd) (ReplayFast.packedGroup 6 0x383a2bcc83108da15e22b8c83108da15c2296c83108da14b207ec83108da03f2312c83108da18946f448678016219a382c59b0e09153e2cd854e8f13166c3c445998b36166245bcb0f116d22d658788b48b271ff42c945978ffa3c742cb4b5d961e3d2240fcb0f1e95194e3298657072506ae59e830d103d069e0d381ab07092d6e0b98294836b06d40db838496b3135c5d284da908f1b847004843908e210c1d84aa7954e1a025abc4ff02de12a25a8c0f907311d3e3aa8bff0e9d2d3e0fd8ba304052d3675d85f91d792d2e5a3850703621a02072c03b01c92cde6f982b91be92cc61e78041074d2cbe59f80990aaa0ff216bcb3d05ca0b5a595cd1f0d763472594ca2b12121f52593cb3d035a0c2c16c4b259ef63df43898f631ecd2c8e46d83b09643170c58fc8950e991e5659e830d01821e521e6c46d106215e46c843cb87960f345a945db8bb616fc0bb4b1d968e13ac0cb84d69637054c58d46d59666011421086d49637011427781da9633368c3d74b178c1a1dd431e8b0c962b205c607878296272d1434d88f30c762a843f6490b9216243c1c94a8d94f2129c5a2485191160264599400b906221445898d8f16222a340054b1389ee002a588cab71af52c3e5a38f4308923d12418cd4102ae350a2cdc831168d11b623684550b352c367e68518951b11bc212404f809e00dc01a46c3951a2a2c1d84055843a015436145d3967a03042e946639a3e047468e43238cc6199c1c9430186460c043ee4a3394662cea585cae515e214f201cc039006906860d0819d0d492c2635581c10d4928a659986b50b9628a4583cbeb0fcd2c1635b86b916a928a65148b3296072cd41d885e30e5d2bfe59a86b30c4e1aaa026c037009a00d257bcb3d035a0c4c16a44e589ca2d0a4fac34d0661108e21189f5167d2bd601e80348d7f2cd431986048d7b1afc35e8b5495e7138c2694ae386262cd256fc0a501092b56050808695a3023c3904a65967a0c2c5324acf9eda23145238ac99ef63df43088f611ecd2b066d1821d1b492afe6f988351be9120e6c88572887f08345a940fd887e03f42414abd812a233a55dce9b1d5d2ae66d187ab1b4903a67b98a8d1ee900c6074803101c92ade6d1820f1b492ac637887ab0ea52aae7aa8f66955320e41d84aa59b923742551c117166909fe6f988391be9090e40d827f0f0509061208243070908d611a823707092a7e05180ba92af255c60d89589513178c4ab4a8780a207ea414cb451ec6184445d8f6b1ef6291a373c6e70dc9208e4118828905b2cec412882c94fb00fc1cc4a6f9a3e3474095c12b025e0e62414c82916a929b677b8f08810f021c28e4a6b9e123c5a534ce590686396a533cb3d062629960d682d094c713f426d4603861a180a526c5b70762239c4ae41d58e9a07543a94a4b9eb229267b58f7a886f10dc1cc4a478e0a166430687750aca18f42c645d38ba62cf2522c6f70e95174e17585d29487209c1d84a3b904e192251ccdd11bcd28de3d9874a8f331e645a34a35968e13fc5104a33904e18ac40d4a318d5e2fc42ca4a298b961ad43464a27966a1acc31486aa944b2d2411c8a238a9a14d250fca1f168d28865a381ad0d01287e0d687378a0e1a022acc5590e6d28760f481d70fcd285e4ba897316a9283e59986b30c3216ca4bdcb43121225ea498cb430dee2a6c3ea428792622cea142c285050e12a2505c883137621ea1a2c50109a90d0e1a28343167d27fe4f189ef0c7527f6280850712a5074e5a187d51212074c0ec874a93e713ac02283a090670a445cb8292905b1c0c40e46c5832e1b12099c5b7106620b2098c13302622d4a4f4c4a318161f924edc7991671066e0cd838493b3227c458863a93871c6c2ca81e912111a6e34d8b44937f0c2c16e49bb8e661cc41c949b98e7e1d1438b49af8b8e05da4d6c147134305bc3ec499f828e06443ec499b83e2088435549838e621a2a4bfcb330c361acc2d9462196761c0c310497d876216dc474895c92f72d0c3e587d511b225e637a83b086431f54190871692e327844f5863a92d328b45178392926f06b444181af0d5124c631388271253190c603881a809700cc02580ea923f0e14395813e921329d4483ca77076124160d681af0e01027604e8b3292070c4418587e48df72ce437d85c48f33134c5d184da888b11143cc46d596660bd436a4901866a0cc247fcb490a9a08fc29c48fd967e153404883fe8c3f187c5a448fb8fc621ec12288f9914e2cea47bc53311db0924123838491c700f446548df86720cc246bc89f10fa1f92469c16d0fb1234622c84570709233e103820b0731233604c83fe91970d0427783a091930c2c175819305b9231e01d81b10069230e5198a35072520b62fe882d0b6d213e4f48423167d2136270836b09ad20f676f8ef0906f3afc76847f99d2e3aaa3bbce971d611dce3bb87728f7337e4707477d9bf238523bcc6251bc51dc66e68de28ed737346f445798af236fa21ac4351b351d9e6c08d9a8b2310d46ca45739b02365227dc76709f615cc2c88e608ecf1dc474c44fb8e6a13ec4268e268e6b1b6c41e8e108db719f441b8dfa8cfb18943bc8de48c4b18943b58dce8c4b15e439a8dc08af315c42bc8daa8ae310d42b88d9689030edc009859f090110d629684351b0517ee0d68b3d03661df2042c3b7018a))) (q (q (ReplayFast.packedGroup 6 0x10145bd8406988b2cf41698b8705b12ede04885ee90e72b4c1fb486f90e621bc6f98df51bd6377c5db8ddc97d3160438e8532978b2d0c566871683eb1f9c0fa868696db0b94534c23905b9276630385510b0a2d221a8c71706a21f5a4e1c66b0fc522de59a8d070a2a03f245acb3513b2270a40fcb430c762d5456988148b2f165c40f45758b2e22d2289c5130ae913de27b8db0884b10946d9481f903e22da2c1c81f1eb515ee2bd8a690b063a92578c57b1d4122662bd8e9e8b273c642c946518186194459a456996822bc42b48b3a8cdb030c3368b3485fb0bf444c8b328cd7030c3358b3496b3061c6224b579666045c25880ea96532ca45a14b4f978a2d1a466cb3f0aaa2332459c8b316792c6e2758b6c948f0bd458d49f583522d5a35bc64d113e1adc2ca46c58d8a2d1a498c4e11261276e4ed8b4691af235c59e49ad832226b2426c84d168d231e1b888c68ef72d142b1877a89030034240445786e627d20cac05703290da622b8368896725bc3a08977148d127e259849e93432fa459e445388a62682596cb4f16712b0e5ac8b4693d327a459e46eb8f8a1bac39886e48a9716142a58ac30a7113d604d84f491c30d0c59688e096332c646d247678ee61d9a62fc587168d2c5658a8b3a98bb032428e4c5b96921c7429a4c599692160429a4c5782f210b262ac71d0661314e4798b4498a3113c5a24c4f968e169c626c4e109a527d622889f498973c5c2c94c45988a2d0a624c05b006913c627883fa988f0b9c16f8b5291bf237c1c24c4592121bd440a4c438dde1b92620cb4514ea23ac3fa4c3f84720b9413a444b889611341c240cd8192032c1c240c38186033459947978f2e22d2606c41b16a50f7e7498e9a832b02fc0ca803887b70f6c1ef8b5296e330345a0878f167d044659a811116e211aa61ec07300ea09d2076cb33012603b255ac915122e30522fbc5f715692d76782864796ba3c543234c3b91163022419c02100322cec38a80a3106530e66d1870b1b4930de6d1821f1b4930d64198b3a986701fc0548274986301ec040827498432ccc2d98bdf0d19307627f8b449837105409d4c19909e279c59f834107f930563e787cd0725303e16583b0953f008400f80190e2a2a7a606ceff08323c02592c021003e347c68e8a6f02422ccc5958b34961b2d0c7a78f551eda2314382860d161a18f43ba8b250b31223e59e888f1813154460987e294d73bdc535859287bf3aec1ef8ebc87b73af41ed8eba87130e2475d4bc79d762f1c75e491393322d02383c9130e0d301602e8b38910f2ce40d688868b0b16145808b3c97ef2cd450986a48da32cf42518bf70f61047608e86d11665300e080839897ff09c403e827697fb2cec6ee879117eb379c6fe4b1f8b9e2c7a5b1cb3319e62d8a525c81f14952a7e2d18a9e8e2b0a7438a4bef9666011417a80e2891b123407a849497db264c4cb83928b5f16bc2dd436987d60cd41b489f497b706dc006837100762f6a5f5c03b074111d608c811b08ea168a3c3ce030f0e37746f34be985b22e0c1684be59212163a5eec0cb00692f6e1c2871f00692f662e1817697af2afc13f83b097772ccc4f685cf0fcd2dbe42789ed16bd210e6f988431be90e961d28bbb074517be42789e70bde2cfa258c0bd017e0e1224fc49f09622d141cc8a8116dd2f467848f7b1e2e3dac2c98bcf903e3d62443c50709511f0e4438a950f852f36427868697972eec2014bc58a0e21325e0cb4509fe1252252c4a514f22d125dfc6710cde0e4a4d0c1a913412ef659e8671175d2dde59f840716ee1002380cb3d13761c025d7c18102fa2ebc59e4bb9914e1e0a5becb7d168502765a18acb14562df204dc09b01392ed6361800307312ec61f88b52975f220c4dd87e2972b2e5459c4b7d902a2ffc3e5471986d61c62388c143053a1c42028c05107312dbe00183b0954703e408086928ce7196c3398aa317510a4659d829516fa0a420ffcb3903fe2dbc1004147828e0bd413849f3884227ca5d6c14b08d12ea65998041084203aa5d0c42117112e7e0d784d6973b00cc01681fe9733223c44580e300822cca09dc13902762d4a5cbc0410731279642789e507fd2a1654287ee972b01445c9c31909512e463348b348bdb2ccc2e785ec9547196c3348aa316652e3659f8403080e024419a83848187030c3368b3497173a9c7618ec50f0a3a4c3fc472d8d661cb25c4c34109c20e825c2cb350b2a2fbc3564b81921a27b44ef40b784e202dc13a4b7f86760ea25bcc11902362d4a5bac10907312db62708b430dee2a6c3a64b6b95360dac26a46419692151c3204b69966619442d94b679686138428d4b65810201ec13748ff96922d9422e88ff0e392d965a4854d0a7614f411e859e91ff167c47f4b6381fa14b43318d0696c3199439985e9135d2d7e1cf8bc3074d2b3e2a683fe948f0f141d848b38f622fec354483193e227dc5aa459b9062166c56748319686166c7b688c5164a291a414c59b10511ff62cd8a468f2f1ff445946478ffa191a3b9c8310f2d13ee534877288db20c4534846d09f63ac22baca690ae91b6e418846d0db638522bdca690af521de534887689ef20c427b446f906211ba21ac46d106210d2212c83108491de6418846d0ef119f6418846d0cf9164623688310b211cd6418846d0e692c3e23688310db6) (ReplayFast.packedGroup 6 0x37745fe8de719b9349670985128113022428e4d2399e22ccc59a8d0716561de2690cc4b11762f3c68dcf6b1ef634662cc8b16824f049c5a947358e6a13ea671c8bb179e292652487fc91a73dcc3618f748e871c24621466180ae02fc46345d78cc20e4c2f481768b83091c469456d8e861702213c56d0bad0fee56d880085f70bec21383fa975b2d0c2a48bac8a83338c5a1453b8aba150429d4d178ff220da156cdf3055a37d268ac0a30731344e2e486b50d1133fe1858b3a97c32f8467f4d118bc628744aa4d0f84721f8a686c8e912de2552182c30505be0b62685cadb16a9341618889a09a0708cc12287e299ff33fc5814d0185fa0b8c3544a19967a08ac59340099432002267fc189031a33ea581caff160533f614d829697c3061c0c58cfa8da72d0c46d86d286070c0c5f04bf19be60ad46fa46af97e21aba67dcb451212200434d88e90e060ec267cc9090d3533de381869a99ab0f041d84add95ba2d52607ca7b14fe2d52316c62d0c412f864ac8be712b91dd63ba8b40961b25bc1d8496d8bf225723bac8f30ee922764138825104625b41d84775968228543198aeb184918f63ba863c90532f8466a889c8b3733542c1859b1052303a423ccd51619145666a859a879b211c28a83cc98df335441447fd99aa1ff241bcbe1106d11b6423851518de11b236dc515108e1b6a451cbe1114519565f08654886b145421a47798a2a211c3bc467d8a2a211c33e45918a2a164239ac515108e1cd2587c515108e2c3a2bcc515108e15e22b8c5150ae103f628a80fc8dc7211c3714625908e14543124867908e219a005c8470016371c6ed460d99aa183231eccd50c7933d65f08ed299df211c6e24ced908e370a675cbe11da933a60a9854908e51fb638487ec976728543a3c5e912a517063a385c10bf914f65a4853d176614d2673caed18493396326872d0d21290e4128a42829305243ec4ce382a61524234416382c61f62670cb350c9a28545138b02962f33543c48b1699bf1b846ee46c398fe0f043614cdd9bfe37243b84cdb908e14542c886e3162215e23bec77d0a25336602f84a880b3020c02c8c0299af2f1c7534cd5968233545a28fb515da3eda66acfb50ad23eda5f0c9131d9d20ae6f68786857316cc5f085a8855b20ac1568b3a856b0ae415a839891a7052446948479b7208cc6dd47d3968e13ac3cc423b9676377c6f58846846708ec59e87d304662cea669cebb07a23af233cc5950cf205da233c18d0312119a668cbcf1ed5331648a891707252a060c6818912122a045a184e11989333e22a83a097d710845f546d3968629d43e5443396860d04219419b8346066a13cc6d304f133363dc84fa99972d0c1a0854708e133261a083a888cf24245408b430682155423342798e2a0e6404b8278998f2d0c53a8b7c998b151c1a0844308e10aa66f982a91be9330e6e486e11ba22fd2660cb4118521f7265fc4ed09a932ae32d8caa997b052c09f4cbb8a2a2cd46838b2b0ae12d8e38a82968a5b14542968b628a2b336c66e851501862cd2617cdd31bce30ba65cc985168132de44c8eb2996b151c2218641176614f2659c9990c8132c60a98baa995f1f143e383928563167415883ca995b2d1c2c08ca48a5b14b407e8b2b1a1132ae445855099530edc1c94ca78b022cf2652c19f194713ac26a4ca1835a26fa64fc03d08aa1d3a60fc635183e163a230cb3d05c62cf411c8460993b04540908c2099373aec3a08ebc9933144c6fe8e1289673aec2598ebc992f03441cc42db967a0b8c16d4c958272101a03fc3ff00fe101a289cc6f0a2513ee63784fa8a8731bc2a1487598de21d2255cc6f0955324e37a872c992313845a34abd880e100c19d8abc991f2cf42c08b82991b2d1c22784d699172d1c21d8c8989c6135a037c06d00de0a3a24cc1730931321e17189be9497141c341489d9d363ad40fe88791daa227477288a51dee1e5c78488bb1896292c3fe4c8582a60b8c11a809104e1320e4ca8b4899031934442887a954b38043c38791154931fe2528a8d073111262248b4698fb159c2b1881298f72d1c275819f09a52e0e59e8b27170629923d9cda30f6636924bbcebb12ee3af2617c6e11bf9303e7a78f54976b2a345da454583aa303c3a943fb8a8a0fea5f1cb450fda30bc409488d8eaa2f8c3a9487f90fe22345aa4c79800a0ec25dac4a5176903b661880ec98ef2d0c21984e1017302e42384c758c5e1a9254fc093153d31ce150829b16a531c6051811097bf05d414a4acb968a14342ee497f96662b2c5ef897e98df388417e8e1e884b10946c88d9891bb2d0c37b88dd0d8f1e9461787168d831b0436383b09757026417a8271175609ba47cc31105ba0b5411588f898db17a41c940e78c662c2206fc0df01ce101207dc10901f610121a4c349066117765a285630bb9288e5a4859f1445298e2278a6298d72ccc21080450f0131a62588480982f2d0c40a8c170fa9199659c819709511986330866507250836106820916a530965a08c250fb9319e6188c33187a02ea301c603167926fe11589be98cb0c44185881a98c7193443d42d3967a0b9438f82d296471724591460f938e183a47ac8f516812ca604c8270933b26745a04b2383861d3a565cb330c361acc346409d96862b2c4848b29013a1bcc5914c619be60ad46fa4b7b967e)) (q (ReplayFast.packedGroup 6 0x1ec270fcf830b3138760b48e1b842a2cb24d2c9e7168603c42e181f50d0e24244d28b7c9c33172434481d90e9d205e40b881918262cea392c55d0e49023611f808c9c2f157c2ad87249c2b2d0c3798a770fad319e11982390d51024e0498c669c271ea458244c794e229cc2634e1180be01743524ca3832e328a707cb3b0ac605cc14744998ac612625adcb3b0ac62d6a706c883195e1f8a6fccdd117eb2fd4692431789d60c5a17dc4e705f5120e3b3848319d911e64538478821f2cd4058810e98e316040608df8822b2cd408a8c709c0f2a6c26d46e78dfa1b9a702c1af0d0137f62838b4b1bf61a0253dca7b1ee537ee0d483849bf306b41898b6c9bef1f244418df18fc62fe43d849c3859e270a6f7c8851bd3196c3f14c1f9bfa150a15ac83518f20ad2130c11700ed094e12982610a6d301e07e852d1a12307c67946359002301c31a4d8d96762bac6c64d9591323652213c42709e5048e091839883432cd445381a0925324a459d4de5913620726f1cb35114e2c0a6f0cb050d55163e5a28a2f0e12163a6dac90d16761ef46da45cb8b961f9a280c501168d376e76388a29bb333c45998b351a0e348c5958dcf999a1e446394dcb98e61de46e54dcd8f0a3a4a6e5c791199922764b5889c9b8f2fec3d84dc5800a290a6d3cda71e11370e2a482390a69370611a82d297af138c0a9855508e515de5eb800317e114662bb85189b7f12c42d1846a9b7b017c4fe4dbb84661f24299424b849a092a6dccfa50a7a15246b74125824a347a6afc77d1abe144a6dbc5430af536d650988a7050e36ca0cac1950e3936ce2db897d0bc616e26d8cf050b2536760608d9c957f2afc3b44daf95e23aca6b9cf091132365477b472184921c82125c24b0b4d2a3e31d8b55151e1f5a5f9cbf30c852e1e59587348e2f0e4c4b486ef0e2d118659e819f08c22e1c6b94dad88fe0bac16e4dab848e16c2374c2490b61163637486e48acb15942c64da98e1233126d3cd931ded049e06681269b432ff469246c19a3e1b0468e41a1966a18cc50a81a10bad367e5e985349b3b0bac0c981269b3703f42b94d978c521ac26caceb31b273b1c6774d3f814a147268cc54d013209d24bbcd4319ea25dc3fc8843199933ae0c98d72990b2d1457588f317c50c966e48dd10ed60c92639cdc90cfa333466f889087b309242d242b198e60f6469f42af85620abc1e545a596760c642d24bb59ee62ed47ba48c58b06211c7b586111ef6231468c4abd967e108455e4c69802a00346424bdb8026005463448758022003c5ed457b90ea15ea255c4ab0af521de43a88768c1b12ac43b45778c1a15da2b2c60d0ac9228e67588a29aff33ac7734cef99d63b9227bc4f719dd10962128cee8a8738642a14ced9b5e33b26b2cd7f16911b463688b3c97d32fa45a448fb846623ea6a6cd4d16791dfe3bf8b3c9a27344c599453b8a762d2265accb5169132966528b4694c7298c5a34b5983162d6260fcd651679170622685c08e8728bc3a142b985722cca5b0cc1f1689243e4878b6093eb27d459c46b78d6e2cd2617c7cd145e1c244c1406180be01820acc15702b11ee66178d2a89f71ee427d4d8f82ea204a414ce171c26150c4144bab8a9a2eaa6c6c7091771357668f8d1d1aba29ba607cc0f1ee92ee659d86331771362e5a28a770dfa307a6c4c6cd0fb618ea6c3c5490a690d1e1a38330821f168c0874d8581221272044c09f0111321e5a28c1f10022bb43ad4b0f8326321a448cb0f09f5220644888810c7529ee53d8f749a431e5c7848d209b072cec118825f052936063de887a961b0a3c03a82948b572c342d54d639bfa1df2617cd63185d34fe69f87149ad33bb477945ab8b5624246b483b08db7001438a45138db6144a6bfc5470b3e14f26bec90910011efe59d87090f7e206269ccf091a7135e659a8633168a2bac57f86ab1612242460f88010e0623ac3964d7796762c5435287091aeb06e41c94d73967a0b8c11c82d88e5f18a432446af966a1cb4357872e9ae3229477b87971e12312c6b7cf61168a2d0c7a7871319c5292645d8a489adb1b8c3b547b98ef21b843dc4d6b8b3a0e9a6b4c8eb11b61fba6b3ca5f14b62c5267acec519e9359632688a71a9931be5e78c6e9ac7357c6fe4d619a3e048c68e4d419a3e34746a08a6e824f0c4c16e41259a3a04940934d5f8f22377a6aacd5509f5357600286c086072d1447483031001356e5a28a7511d220022e0c1910b8125e64bc87588eff229c3bf4d598b063daa279c05f09e5355e75d89731d79355669a87b88e871efc3a14d539d763af44bb8b0c916f178c5c2449f9506127a2e9c8b70a5a174c6784b8b99ea2f1c5c543259a561b846fe4303864a0c0a6a8c3c507310b6e18582da9a9f385c2a14c7f9ee631fc7ba4d4d8f7a22143f246d1982a229c3684d4b887a126c6744d4980ca300a6a3cdad19d935161e48b7e9a873b0c67a4d41878a1b02263c4c7121134fe1e98c729a7b08f411f838490532264289882883572cf406081aa8deb1c0c53b86f51a7720943934d399896338a694cec7114a33ac3cb8ee511763bdc6944b8f84e62e3c13a4d378dc6374a69ac6e30ee120de3fc84b3106d34ce74e8eae9a633b0c67a8ee09a5f242431a4d2d97e200145eb4d2b9ba63372694cbd10ff9349e00287689a372f3c7d28d1a99bb) (q (ReplayFast.packedGroup 6 0xa5a039cb47036206a46d181dd03be07843d98ab901c20f041d88da5043239e40a88ac10f320e1c1c684e709c201cc273838d070e06c403d808300f2105409d8b41021a05e44ca88fe80f7138427281a9036201ec2cf81ee80f70f045a4809d012e2672039c0730042020c03c8415027204ec086842b02f212542fc84b507c60fa425c407380f601cc5a0849d1682167c4c2840480f72d0c0d68b3d03ba077c0f081b1004239e40a8817b00f6168c04081211666196c4458ec1081210142ac88db13ce1a244dc8c9d0b86185c2a683d282f7043409a8021076617e41f183e507ce12dc2178989096a05ec216498998ae2f0224ec99516910f4e4618b4883df153404b840881c303845a386a10676368c6d28e791a9219840f78ecd1c9507be7618b4881c3368c6d28e791a921a84002833b01c20f4c0f78ec3169107be5a38da31b4a08640f783b50362015c26a84d1071a0e3c5ee8b3d122612742928b41130a101a24ec9130a9a2d1c5bd898b131a14e43928b3b1cb62d044c4839283df3b345998b470f662ae41d88da30b3e315400a83b714ce196c445854d01222f2c204861b13ce0e340fa85b309aa1e642e181ef03be07742278b4513160e4c72d8b3b093a2d040378a0919cd1c962b0872494cf2cf423f80cd14cd3b365a381a908ba1342765cb4709c2110c3cc4c5598aa0e12390c08f0e413b1622484d09d8726545a0499d969226742024ec1835e06a40d681df03ba167c59e8b491116196c57e8c09120a08cc14b4cc989c23322561c4db15863afe5808b3c855f16741578eb9812e2e3a75bcb3b10461ef44944eb19df222bc3cb88bb0e0a146431e85991d5b3dec7b58bcf18962a6e6b48f0a89cb2a6c2724eab968e13b42694ea98ab22b3429e4e5b8886113c72d8b4296530b942a6823916513a9611c854d016d044e05885c502260e624e4c9c913a22d5255fcdcb157e333224bcb3313da28a223ac5a308ea125a751c7b91a4923164628ccd166e1a8204ac09b012a17b2750c09b013217b274fcf070c8d3a6617e885104e12ea65998335067612c41cc85a31751045618c811498a713fc62943dd96860d0463b43d5932a2d02158c29d053e0ac41ea83dd07313a0604b8e81171d3a5e17a8b28978b1bdc5e24e9580fa3a02748c2071d212c76283836b16393a460b38200810f027c043472980fe1ca2500ca0113bd3a3e59e887d11361f92746cb3b114e2c52736cb39032e141c7364e8b82ea206213bc2ef04ed3a2627f8b1c9ccb39945a44e8795fa2d242c28afd0a792de659c850700ba391a098c13116f22e125d0c0470b8e2e82742cb470b0231ea094cb33012a107409480e29d070e142f381a7834e3122613cb390326309a5e5cb3f17961002740cb3f01522f2c73d4e278ee62ce46c88d991c4d39fe6e8823b1bda2a9273ec07300f2100273dc0a900fa100273cc215167126be1c98323135d1ee629687731b32351c6e986250f720c9273bcf7b162f166458b4e758b9e2a643ab4e7399e613ea263cb351212131c2f185949ce313e426a4d5f8cfa357a448cddf1121303e6078f729cdf2cd468486630b2138e62228e38905f20bc099443b968e10ec27f84d8962f1e2458b863d1602159267ec00d0b3e024428e46a19b46369459c8ac119f9042e05386a1021539b610580530df5339e5a088f319cd39ae4798a1512a5261e4c38b4099bf2d242c08a248f2b2cf4172822b0f2931ae599809905ea31aa462ccf316662cd4684866318e5144e7b188c516890c9629687731b32351c2b986e3064a372433e851319be1df2734c233047227a246ec8dd1685399e3348c629ccb158c29b44978696125a731c9851681398615383b09b771ef459d857f0ac236ea088cb350b460e6404f8110817302e42344e5f870a34f4258808895632ac42e24de9911637a272ec65b120938be1888e2e9cb730bc5a245678ace2d0270dc0bf006936060b38e1a98c7229c6c047d1914e1f446314e5984f62f8a610c72d1841395e1188ddc9cab19544524e53930a2d02728ca091849393e0ba87f49a1f08cc68742fb8afa0bea150cb3b0462157415082929c93004c00b8e48855f0f241e782ae9c9b34f45114e4b8a9a0264210859f08111f3e45387ce80132b9c0044e4988ba37f2715c58113b138660b38398984f08341004205919e08123e7c7cf13d1269655c87b30761268e4dd8e2a931f220c37b87528567263c4c589bb01e2309c5a18b33111638642e189a513461a1a157c2b3055d391e18c879c9c8b158421584a08d93347c3648d1c9c8734f46c34e4189da136a46ecad911b9305659d8c15177138fe3198b3a9c7b1c243754e3b96420e4a46ecb431532237265ec89f0b2a1c6c26340938e2a024c1cc4bf9845a32f2353c6ad17f21a9a71cc3850e5632f2631c88b18c538de069838500b61782690c21d19fb08541cc45a186321682183c30719f904b609683988427084c108c21116a507f674d81fd1d6a33bc43c8ef7114622bc6904c8b832e322a414c877105138d615283ca9c670e642ce8053078d371e0d68dc7126d38c618c85e09913065c6444dfb8cd21ef4453893681a706c46fd40b38166034c0ff4e2f82ea12a2716c88311650ace15b82b3073138ae376874c9c532cec18c8e0e935b08f44d64e27890638965888d469c47265c1c94e219136) (ReplayFast.packedGroup 6 0x210e3c888431676000c154839899473a346828b148de31bc469d4813968a2bac4798812834f031c01d81a696e72ce41008b73040532763de8e2c992f2cd43198a0d114e19a43554c919572335435046358c6a2d12645c2330f921422644c7a100060d221f3c3e702d20e62637c98516811ab63568b48985715a45728644949b026475248c3969211fc32046ad91862b34356409f94662932045c08b013e147232fc5691856197a282c4f90a0a2d4a62bc9670b7131567c18b1d1add05261c284450291306e7b08a511ec52a264b38a8898232d242a3843d1cc916fe2df8c098bbe05da5fccee10ffb3be4457879711763ab43fe495f966a0c441858e3f0d490f462808e2e83df254c4af817707a207ba5e2cbc5168525de6a1897712de3aea5f9c6f10f561d525d2c175110d1e5659c81750e0633fc25441ab967a1e545d281aa97832d246cf8538974f145c4e48bca9737169c7654a118cb62bec5088b80972326ec3a64a6985c629a25a5cb4706ea2d2a58ecb4709fe113c26c4aef88aa16a2471c37111c50136026838482f715540bd4aed8fc61f9459c831100ba12a40d74ac59b0e2d222b4c569168a2bb45a04ac1831a062c33186c1166909fe370827f16752ab62e7888b0d2107ce11181f30b552a3e112890894cf0dac66744f789ee368c212846f1af62e9c6d249f9967e2ccc21089f88ad72d1459d8aef0ad513a6599804709d1286e5478b4293372cd42b685b71436266a4e1cdb9169126be38389ae937b357c19247b99c6e2ce238bc717168515e62bc87b8834f00440d349b98af23a8a4d8ce43169120be6fe8b468723222c1c8436586ca20ba4cece89168d26367188b38822b045459a4989847e33f2481ce91167123964418e98919b13fc645483999122d1a414ce49168d20766fb8b3c900b391c59c4307860e2cea3e7cd8116711f063e78b3c8f0f37a459e447988f22cd2395cdef16791c866518b46862f0dac18b46e98dd22d2238acdab16911b8e2808aac8c8b2d2432285328d5b2d2461587c08187030c59e46a787da1c82043c0bd010d1a2658e8b468c2f2cec5f9881c82170c440854447888e2fe22d5c6a71669164e6048b3c8acf2c044e142b590720ad2298cdf116790d261a48efe8a37007400c86a089df008c00f86a089732cec395813a834306841c944b7925a3a4a25acb431ea231ba24ac3191722240a235c5fd0e1e16e222bcb4302a613bc28d4451846615645628534886f1384024442f8b263c14783878f1dba20f207dc0fb167d10b67068b3c88130f143d043f9804e1c72049c093167d0fa658483b087cf08040708c9687cb2464648879887c724643e943d3967a26ec70640938a9a08c459f809907fe100c05b80f901250ace39682b2845f0244117827087230bf450c438f831a08221c5c2291ae90e1e1a183fe831f0a74103818e86933c045b88436856f33cc5998d07166a1b8c1e68da31b4a2ae473c8d5c856726c44da86ac8533029c3ee4209966a1cb41d886290d5907be22a83a282032cfc19d8b7f02022dea0f0cb3f0682233207dc33507fd037e07d80df092505ee04b827282f30d0c03f415186660d2209cc209043211da09ac399119e087423b4121866a115a086c4eb074903fe59c81ad0a0e0c2c37d820100a6386203cc0a900f20a62070c201005e12a2067c6691426033a061c5511822128a04ece2f01032e6c0fd407b82ea12a2039c66d0cb61b5202ccd0901c201643d98ac11572368c6d28e79043201cc5a48995168101ce3418b4311a613541c88e931e9e2d1c273838d070e13441e08b2516e2364407e8773084a002c6518d7b0906375c4378f831d9a113c5a28f6116823bb40398319063a0c4c59d8ddd1c1237ac5528c1b03de167c29886611e223e946788cdb1a5620a42d58edc80e72d0c1e083b1089e2d1453a8387071a0e3c039807b089e2d1422488eb15d61fd40ba87090952017c02e80570e3a17e450483b7198a256a03dcb3b00f602a409c8725186a14bc29285ab00fd01ee0f7852f0a5220ca039c449013e028c59d8b4100e61c742278057006a2d1407f8a7511d62bac72784a880e72d244ca8b4080b303845a381b100e6016404f871d19062d0202ccb4719462b046d18da51cf203840f081df03ba06c40d48073010206b40d78059168e2b046d18da51cf203840f081df03ba06a4039802100f62ccc2d1846b0962116c6418b4080b32d247658b4716921c740458b430f662ae41e083b108b6167c2248e09167a0084560854d1cbe23fc11f8cfd1666159c061888b0276396c0bd8d0901fa1dcc2128d7b0906375c6c88b2519e2336c6e98ded0f0e2d242b3854d01162d0c5a387b315720f041d88b4515023e947b08da31b4a08647c18059168a23943fa880913162f2c20c8cc080b3016466e880b18822d0202ccb331116153404583b71b46369473c83930b86027402c81210d122f2a04ecf110a9a022c7a787b3078219746d181511a1203f43b98425001635ec2418dd710de043409a8179013a0adc0af80ba813b2d4c20f83d307163a4c1598b7107f23b7404e42b385662f2a1e9c2b311f905ee3548b45168223ac6208805198210644de8bca82772d8c59d409d9dda20a2040c1a90042113c2288b4901a6027c03d8dbf166501ee0d68b3d15fa06bc32d888b120a30241198b3b0e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x11da34eceff081e3c021e8c2cd0bb22d0c224861b0e5e2d1c227845b08ba1c7c59a89b7109622c444f869d0d2e017c5a288f30bc60f444798b3313fe24245b481f7198126de30d8b35168e1cbc22d845d141a1c7c599844f168a11242ec8b43059a0b0c3358a2711e6178c48487f5100205d41fc486580be05d44434849966a28345a28b3b114e18cc575847915fe35e458483f9121205d434d472f932a2d2230dcb470196032438e8c828a1f186c39744a18a1e12823b2cb3f1866025c74a80ba8cf304e41068b53043e11da2cac3c919fd100659f80990a9a03ea1f9ceff16e21e841f983c51ad500960128b4687f3017c28084a885671f2c60087d6851f213c09ecc2913bd009601287c916921f1c3e2886510b621a4335845d08b6033438f8b351666283409e8cc517da17a433c416b8dee1d5a09eccc513bd03de2838b6a804b009459980c7018a2d1c038c71d034900964cb8025132626ea012cb47034a117422d80cd166a265c506844f168a212444284490bb22d0c16782cd058619ac1598175168e212422485d916860b3c16682c9058619ac227845d08b62d140668b35141a01c442789ed13ce278c4f783f91b1a1d0c37786fd1672009459f8b4708ba11245a18501027a01ec013859e804b100444f88b1026e18ec25d88f3100215a456d828f00de0a545aa871d00ea009c0128b2d01ee2a440b54401966a28346408a2715f6321a1fcc07113ce213c5a3845d08b6033459a899707f2117422d80cd166a28342278b45059a0b241618b39026e14042838cc511e62ecc5f643f993ae3202159cc4307f2218457c8afb144e0acc28084c716c10ace59a8a0d144e2d145a38b4309aa13b41598393194a2c6c2e486f7121224c43a987d716c22b4c19b88d5160a0ec42ca805f15610fe65a18c43168a2214640889f11622fb4159850116c227fc3b242b3968e135458d85c2834b26545a4416b81a204d209bc1751b7e0fe47174071968e117422d80cd166a28342278b4502ea212444284490bb20b3c16682c30cd601c45a3845d08b61c7c442866b019a2cd45078a0d089e2d140ba8849089217645a182cf059a0b241618d8d0e861bbc37e8913130a265459f813d026e2cd45078b47089e2d14224805f004e1c7403785690566200453a89090e5a1f9c2e44137910e2cb403d84bb11e6344448483b1100200142b4828f00de0a5429c871d00ea03442ac80250732305c6f440719be2140452784d50952017c01384790e3a2cec038806900de14842b0855d026e21844ef81a517d904de2768501166a2d0c640859515f22bec4db893118022b4c3eb8b0506860cdc20083ff08ee05ac09b8c26834b069458d4df1968e117422d871f110a19ac0668b35141e28342278b4502ea11242ec8b43058637c402f802708f21c7403785691bde23cc4004df188ba116c38f88850cd6033459a8a0f141a113c5a285d916860b0c6f888f3168937c66f889091a22221a6f8c44f08920b0c31a88010ad201bc38e83b517d937be59a8a7714ea242439687e70b7a2fb26f4c06507490ace59a88eb056504f65a18b47089e2d1459c86ef0e8605d42248501149e135403d820109da04f401381390faa1f5c38e8559068601a4037840107fe15842ae813702d62d4a643cb39166a2d1447984c719c2200464380050ad22b6c3558605051e0a54582805f00ea2cb40688a91026937863bc86e10ef9324e3ea8ad316a928c65188b34936f2d0c56c86d319261d62424cb471092113c4ca8b4890932d1c015884901921c746414849968a2d1c261802b123211242ec8b43059a0b24161866b166a26146418a0d0e3a0dac4db8b35168e00ac5a2844919061c7448c866b05860b2416685d9098601c41b588f300d201b44c28b3f141a2d0c1678afd10c22be457d8a27098e37840ba84a900be11e435b85951cd60cbc037829714c22c142908849174e21ca6f0cb45144e131c5a3869b0ad223fa4dbc9df109e278c4f78dbf02ea37a42f185e917da310c42f8a271212360434d8b6115b626dc54e8de09bd32d144798b350d6e39ac1978b131542342a6dfc06900da01c433584a90402038402f847900de0a5c29080d11d2a2f2c5a883fe80f7310c03d45d99b7e37a45a48443168d0f463fa83d110010a7614e85d89bdb27247804de9932a2d026dfcde91b7e2cfa6f4c985168136fe16482cf1b7e26545a04dbf9692151c48985349b73186415c44d98a0213626d5c9bb1b3f2a6437b8b1e996726145048b3f0c7e32ca693c98519662cfa626cb251572349c3504217842e2d4a26ec4e10a0e13722ffc90d0bfd27062e7874c8e5f1acc4e0872e82c731345a34145828a058a239c54709220d0453c84729b0f0dac59c85071c0936064798ae7154220026bacd9116722ccc6788b2b19b5357e0be817f1a933314504895291ef15a457088f7169134ee0d68e5d167934ae0538bf68e371c6c2ca81e90761292e37b8b90855b0ab466649779a8625dc75e484386d6292a156c2ad108534167b588bd1ced33fe19d83a68bd713842f54c0b98161d2a67ec0fd0a5a341c3308cf0865f254c197895a99bb2ce40d88057131933562c08585167a19a44f441fd9d2607f25ffc14b002e34f42a48bfe95eb2cd450a847888c32cf42c0846088c734f422d84628347068c1b88af4999f2cd43348a130e35) (ReplayFast.packedGroup 6 0x37c62d387988ddf2d0c62186ef14a61f52449c1f11211001e44980069bdf2d242cf8a248fb32ce410e87d8950f2ce41858245035a03d23eccb3906322a1a0b0cb4709fe1c820a1c14302c211743ec4ded808e01143a64ca7994e2d2249ec9ed0b9e24f23d8c7b117f61aa2160c2c112a537a622484d09bcb2ccc2e781f4850f2cec3de88a7050d2a2e0d784d4894b3dcc7ba8a8b094a18726dfcab716712e2e5c58d4297cb2f945a2420d967208340cb81fe9b7b2d242a4843d046239926dac66d0cb60b426c6c54d19eb0f5460b47f99a8633d466b87f89af3026405b4c8199022cfa696cccd15ff146c3d98d2c83c32cfc21081e095972cfc6408d3c8a1b2ce402e850d15fd1cde5a385fb0e6d0d365a2834d159529265a48b410c56183c66085691226261429c854d167d166e7b18ef7115e3c2c3cb8c4b0b362f3c3238a491e0a03a43d04c0b98161d426bac6ff1681211e5a38197163904ce59d81331bca17f2016c033005a2cb228acf4f1eaa211c58085149ad71044205820c9aa32ce41018dbd040134fe50b85fd07490396599809908420b940724d2986d606b426e4c3b966618642f64c0980ba184a2dec5bd18112c1e59e865b18751a36583868c9a231a9c38e4d058a0e394c766859f167d33fe0c0817d1532171c5c840f596722cec5a284ff01e9330e0648d8495c315a457086448b0f15942c38518823b347c68e8b25023a12ca522c4ed09c213ac5a18895148920d641a82a3167532fe59c805d110d32b627f8b468483090469f4081810212a24e1cf83168e2d241188fa50b6235bc22189c282b72d24580823102b6113c5a34ca7889e056a004caa111622bec0044ca5979e3412648c07f00fa147c149407d815201f420241719676158c0b84c81884210022e9c5d3169226545a045d39902222c6bd8b390ba6389a643c2311c5100fe01f80ee99032d045a389951692222c65384830a5a33c407e8d0711162cf40608af71671315e73f8d4e88ef11dc5a24999930a266459f854d182d309e59d8b45089e03d260bc53917aa14da602cb470a562f54344450991da1422600ccbf168d1026204834897d7170c3a740f596722d143bd85dd01ea01d24d6cded1dfd23f60ce8d5e91132cfc1f688fc88b311644d6487990f2222466b8eb2974b380472b8dea91df284c4778cc512a515ce29685728d6318cc50a86b08df32d1c2758b1c86cb0dbc1b88d3c826725944b183650df204ca5b4c65b1a990b262b482c89613196c5048b8095ff2ce40b98b929563226444b8eb30caa34a250ecd8d17d9279e5a188d914ea0aca316cb3b0c5a36d24dbcb251ac235443b4499f9b32351a425cd4f04723822159c2b316850cc61b7833090930dc45f546c79152208a28ec08f0a390b2e13d82cb0d3518e6599872d0c7110e63638b428853106c214811f081a10e23cacdeb1c0102ee20680ba8efb3584696472f969209140ad463f804a2d0230ec7b31921186e2598d428bb337243708734856f15cc15b458d93ce18743484553804a2d02299c533168d14ae2958b46860f1cb4183453386d632b2295c50706d61c82278c36b194911ee224850108f6200223ec44902ea11f43fa4477921218d221fc6450a66264459f43e994ea29dc58143e78bc6315a1e8c1eb0e9d0cce59a86290d56088c3ee42cf92d23102012c025059e0b364c282cd167d01d659d817301c22d6c707807507cd0c1e4428db8859b26544cc8a24859305d41458bb8858730145d242a1966a18cc45382a0858307444ae42a1992e283411083e884e30a0c68c426b91aa0ec2121cb3b114e18cc121422f945e23cc4cb8969198a2eca0feca090c7d056e5a485630c8904de2a984f080df0d0c70a406382da267a030c333068d009e37e858c804b186c5a3872f08b6117438f8b330cd60b0c16685d9168611242278849168a00945708569059e261459f89130c3d0096012866b05860b342ec8b430892186c3978b47089e116c22e871f16662cd45068b4505920b041e884790d6e07f413582710a022a8423b852b02ea0b0416182c9059a17640128b470c361cbc22d845d0e3e19ac5a184491672113c5998849166a28341e8847903fa09ac23b8e2f130a0804070802700c22cfc38e80630a9a08bc09b806d00de056c05a8159083e106c15083070ac210fa295c84b18821a6c396820913fe1f9c2e44271968a23cc59a8a0d16661adc4aa8d5b10021c6c104884b116227fc50e426b889e2d144798b4308ba11241e28a770d3620040ba850109520804070802700c21c74031806900de056c290827102b207120fec0251b92219c30d8d0701fa1dcc2128dd510de2d1c397845b08ba1c7c59a8b331c4e39fc33582c3059a17645a184491672113c4248a0d07a211e46ef8cc30a8615ec3708f11168a1c4c7b08f831e9e0b3c28389b7078a29dc34d81750f2a35d407080270ee226141a4871d0efa3b740378af104d614ac776886b1f4a2e040fe49b796722d1c283861b166a1cbc22d845d141a1c7c59983d10d6e19ac23c82c3059a17645a18449089e21245a282cf059211dc42f885b109622c44c2836b09aa26dc59f81751c5e04dc013841b0e3a01b403783070e4926de620869b0d1608244ff81851bdd11de59a8a0d08f22fdc67080a7000a31040ba80e1027509ae5a3826b04f60dac65684d509da)) (q (ReplayFast.packedGroup 6 0x36420d5c2f9168a1f445a382b704da079c7048b01130e2d240788e931bfa375c0d584ab0f22353c7078ba5087e2d242218e5b11ba244c59f8b411692153429c828d0a3a264c62d83b51c4510fe21f8985168110fe59f854d122614f217cc98716921f445a381e716020be4118823f047a2cec34f85a701fa2ce46848dfb0db90be6580891316922f045a0854d130a2cfa15bcb3911061f445a381e71602261c5a480f11d2610fc3e88b4701e23a4c4c38b491602079c15b8661032e1be45a282f91a1203f4713443f9af6120c07e852d1a1233cc48985cf087e2d1c15b866105f110fe5a2844f09fe3b342688dfb035e2cec58d86e91be10be65a48b0117f60adc5a38e270a5a33cc48989d705f210fc2c68b3f130a2d022c6ca13121a2d2465a86a716861c7437b8a991d5210e42c68c56887f243c44182b7168e2cec3108e5b19521c7217cc9131692389c2968cf311060adc5a382ff13160be459f8443196a188215bcd0701fa389a136c62d0fa22d1c0788e930cd6079c58089871692284c36a80bd017e1c741368e270a5a33cc48989d7110a0adc2968cf3110a19ac21f89130a5a33cc5a38b490e3a142438a800106de2d044cb8b3902c22e6c6d58b42887f2cec3de88a70d522d044c9899713750ade5a286210a7a1564487858d122614f42ac8e93121a16e425b8925168226144c98997167e32d438b426d968e2d2438e8e0904da382415b84f71b2109b65a2843f084a37f46eb81ab09561e446a78ba504da383a36ac0f11d2619ac0f38d0701fa389c68380fd0ee6109470481ab0f7a229c441890f0d521cc45f68b408d3f1dcc2128e091676377460d84ab1a9e389c552462d9a1203f43b984250fa22d1c4c38b49166a02fc05e81e71c122c043168dfd1bae06ac25587911a9e2e945a08985167e15344898c5a8c5b342407e8e268b1b173c48788850bc61a64556858d0c32185459f8cb516862a644b4897a8c432cec3de88a70d522cec45387bd050e284c5a3890d167237ec39884d10a0236cc316862113761a7c477443f968e11bc6bd84eb108e2ce215bcb491bfa375c0d584ab0f22353c5d28775167e15344898c5a83cf18fc0f38b3884db158c21f41e78fa22d1c58089871692079c765837106de11fc6938b4083cf079c6bd826d1a0e03f424187d1168e11bc212885310d6261c5a480f11d262d0c37b8a9913821b5415b8d908dab37f46038dd31b6e33f45fe42eb872e0ffa136cb47130e31c45a441e79672064c3e88b01130e2d245a3826d1d96110c1b8836f09a236b40f38a4684db03c4749898716921f4458081930df22d145a384eb0daa0bac022886910a621ac430886d1686237437b8a99167e39d410781db1692244c11c8b0f18e2337c1368c1716762cd42248569142612fc4168de28dab1f44580898716921b540c98b471d96110c1b8836f09a236b40f38a468dab03c474989871692064c37c8b4511ba1b5459f47d18fa218fc6728e010daa2cfc4c28b409c033394679852d1af636443b98425090637f43e88b39130e2d2470087d11672261c5a48c71168d380615b8c071ba636dc5fe8b471bef0b942c0863f19411f466728cf30fa23394679852d1c4e38246728cf30a5a1dcc21281ab0f7a229c33489e88fa338242968773084a389c6fe84ab1a9e301c3e84ce58cb603c47498b8114122d0217ccb4315321bdc25f85cf110a0be46fb8e1519ca16da6fbc9111279339630c8ce4835737f40d54cdb8cae2eba62bc9250b71292e4418a4a930f26545a047d19b222ce459a8d090cc6336a15bccf30a5a0ada264c86f099106ae25581ab1a9d17c66a784aa8993315c25541ab9bae08ea078c0f109ee3642078c00b0be203c43e880f11b9206ac30688771c16132407881ab0c1a382c5a38b3919fa38b45a444c99bba2a942648b468fa32cec700860d1c1638b45a48e37168d17c66ea886f0c1a21dc73f8e091c161e542f88e09168e38fc6838e0c8be31f445a48d091a0e03042f88cf30a5a120c6fb8987167d1f4607e8e268be32bf43e887310e6617c271fc0fd1c4d38de67e8b389c6303f43b944c9967238c46388b490992389a718cd0701fa389a716c995168133f60d682e50b0218fc4df4c079bae374c41541ab81e237246fe8c1b03560b946038b49168e160431f8ca1167106ae5a381ab1a0e03f47134c079c4e13263de888301fa342445384c90e621ccc2f840f19b922cf470488830c1a37f460d8e010f7a389c07e852d180e34246838cf3114e19343548b47167233f457e87330e622d1c5808b49046203c459f854d0d4e244c62d4e199a1203f471347959676377c37087949c1f2cec6ee87910f2938366388b388a1f209c2874e019bbe2cec00586e110e137f60058dd710dd37de36a8d7a954b375c6f58aa49b9f13dc6e4800b1baa21ba60dcddd1676002c438886f0f2237246ea48919a861fe45a684ef09f511060b784408cfb19f444846cb9a3e1b2c68e44b59ea222ac3cb8a6b096927ee4f6865b02792626009898893f317f45aa8a9d12b9027659c831102ea02722c4c9f90b1227ea250ce53167d10062008384828f02642a68146863b0c7421584a0828f08f40a3444d889a2eb2448cdcf112100fe74b82f5029a0e642d1803e8f172c946b0878b0ed1295602b84a883373d847b18c1b14aa25720a4c19b0291) (ReplayFast.packedGroup 6 0x2d1c5a4836f01563932250cb3b11da38a2123c985168102ae5a384ff1d9902360468e53167d0236055808c82e32ce41898cbe811b28ac0468b490a9a244c5e040ab824202ac59d8a2b16922d043188969076a0da469e40ab811a2d1c5158b49015608c465340ab9682261459f408d8156091c4b483b514562d2409080a7011a28bc5a38987145a160459e8bbf0942203c1888171070a2d041b48985167d12865a485850b0227a411988071692029c7148b38815728ac046824712d22d040558b471692004c1da83228157261459f408d848e28b45178a2b16922d1c2c08b3d177e16144c38121014e2cec0558e53167e0234250823317b62ccc15544a18b0a2d1c2c089e8815b1c1c4fd408d87da2d1c2c08b3d177e161405388030e022ccc05e808c81572bc41238a2f1682331452f84a106222cec1238969145a28bc5158b49168e160459e8bbf0b0a261c09084490c5604f44f482330f7a2dd45cd8b470b021534427831116762cf42c284fd028e02644dd8b070aa2223c472878102ae02ac056804709ae05dc276875103862a925cdcb3305552dd65a483b506d20e12578cb3f130a2d02155c2ab16792a9605b81ff173a394c3d583b1000a0e644898c330805297e1b58b468943091c4b483b514562d245a38987167201744fa838506d21282123c1ed024105c6123817094b718c46438b3a930f261c15b8968930f2cd452e8a2f14b2296c59a8a2b130e048252dca130e8d261e5a38b49076a394c59f8369168218cc59d856311da1f0a3a3c17d198a1d1a2e3ca990b8d1cbe1a1843883f3194c44581f88b7721844348782891718fc16e44639496161472043238b3e0d4a163c85304750ad65a485810e5d04865a38a2b1692297452d8a2f145a048459a82c70b022cf4509832316820ad45f68913167e17a423c8b3b06a7158c1188d8c858f048459a8a5d14b60ad459f8a2d145e048459a8323142628ac5a48a5908922d04117891317da0ed42f482c708920b32163cb3d08f22cec1b48508856b2d0450a8c24824328ac5a48b4702422cf42c08449059a2d02155c9bb160d048659c8121145a28bc5df8b4714562d2452e8a5f14b629645a08a4717da244c4c28cc5167e0aac5a08a5b130a2cfc5178a4717da29746608b39024228ac22482b5145e33145f68b39168e06cc5168bbf0b7e261459f8913141228ac5a484490b0a133c4ef884f06a6034c48084870f850ad65a381a9076a288a155c2c705560c4418c83131ace205c2a68bc1141216144ef884f167e15344dd85bf13b2223c583885104ea1e04599804105690d4e0d481b3035a2cfc6c6854d012222242b18bcb16761bfc20c8b07078a2ea2155cb4714b228bc52e82ab058f2cec4c6850d1682017c6af8bec855704845168a2f130e2d1c5158a5d14b20aac0908a2f130e2d1c52e8a5914562d045f682c709121f0a163c4a90b76017c6af42ab96722efc5a08a0917da1f0c24484a900be38446af412195e2291c4b483b5145e33145528b3b14b608cc52f878311520c4440c8b39145a2efc4c38b4714562d2452e8a5908922d046608a09122608941a9823f047a08e469e848b032e06cc2df85a70242240447e895d090e0c0419584630762161416382ab0fc6302c548887e8b8f171c5254b6994122d0244ec89d1485122e5158b49076a34f411e823f168e297452c84490b4e04844808d5f09163362578ca5d14b62cfc7288b40954b28ac1188b48950f23f45a04a47932e2d024decddd1a69261e5a384ff1671211648c836b14120b0205ccccb01722dd23e8cb3b1bbe1b84143cde7183d079e7498d9313322d3475784ef05523a6c69b8bf483572ce40d587d1168e0dac0788e93130e2d24580852b1d96141c6bd8b4308de1bdc54c81e701fa342414387d1168e261c5a481ab160214ac6bd81e701fa341c3308d0506d6141c7298b3f01e23a4c7658b4315321bdc44188290d4e0e1438e8ea9069a381421c89350e990a1e59d8dfb1b221b742688d99168a11246a38287097e269207ec0fd19da36446cd41e781e23a4c3e88b0103562d1c1b5898716923b2c5a1852b11061bdc67f8d7b08de394c59f81e71c121c3c2f8815b168a2d046178bec907f1d9c69b8dbf1af5132643384c88be31dac429886f1c1e17c2387c76b10a621bc11d85f080f728bc03d447588ea2d12110c83f044208944228b550e1e1f6a21ace31086926667648cee93173b246bf48a39d92228a4bdcec71afd21e6578887892bf2bc475a4899913221e2477c8991d69150e6ff854291bb37fc69248cd9bd6380a27bc4f71ba921b627b8dd6801713dc0054425884a3752429c4251bad1dae212800a879b0f343b54771879a1dc23b3c3cd1ba514b629687668ee714b43b940fd81fa1d9a117c22f1681016602c8b3480eb01d459c45798af23782421c1b31b8d14262848b488483003412047c393322d2238ac18311dd0cce1998b4089bb0dac26e46d5993a2cf234fcb9b168d118e2318b488d1b15e44de462d99b62cf2310ca871675050e0d481428b1b302459c44f189e22d1a28ecb6916790a7614e8b3a8957210c5a3448395ae1f0a1b6c31312bd069e1b681a6888326545a441918322110221fc68d16650be660b8b48804f28bc013422d9b022d12031c22d00c50ade4cb8b40851b003c5ff426d919a2d1a0d5c1ab09ee))) (q (q (ReplayFast.packedGroup 6 0x3074013824f16760b1c0ba87a105ba21dc44b8655114a1e5c6b78c4b1e123bdc6c98cb70fa234dc0808d8304ce1874233868499cb2d044cb89930cb60b3438048f7968a23cc6428be311ee2cea125cb471d96092c3204c55838606fc3a54c0f930a2d024a0c985167d02be5a08941168202bc5808b470b021cac0dc8bed0e6125064ca8b48815f02bc351cb47036206a45a184e11682069469d879915fa0dbc5a48985167e167c4d8443b9a121a8c68340af96862d1c270843b09562d040d283e502c613642688b41132a2d245a08985167e2d1c1b88b4511e628244ae8b43034a138424880af0296167a057cb431682196c4c28b3f0a8e1384248836f06e202bc57e89b0815f261459f8941132a17bc32080af18a9224676e8e9b1d5e2ab43b18b8b11222ae427d4aad92be266253fce9b181d29ee4e287da90633dcc7ba8a7b155a29fc4184c0f9d5e2fe66a18762975f22ec5d747639dba2fe233ac1c313761d8a234c72908d2131433a85a680ef087403b4aad981e197430c86cf15592b767658381183525364a68634929f2d1c4a8894f0a0e3b1431a49779d26342459a8d7b1a8625dc75d8ebd023a1de41eb896f0c392036406880917c525365a2805f0a02253454e8e2f15ba1fd266dce931a1203f459a89991b263a6c08e87671b4118de5a3844f0c6d336637b88c495e72d1c2218af2991b13fc6464cbf93ea169a5e8c8bb1b262f42654c6f71ce9329675e8ea71b29172e0e085ca993b11243e94941927e25044ef4c87837e16a262bc34517aa135a203cb3f0682151c2034c55898a169c0358640988728bc6214c1d945e260a534c193062218fc5344c1b967e0d042a383fe97ff2ffc62a4c179c1618fc70444719686112c2384c0b8cae222c2e1869083f305fc0c081f89813110c2278d2f1685301e59d8ddf0dc23552232c4651ea92ffe7888c4a97fb1e4c6c94bf58dc237e25f4c1b116712f4677b8baf97a22c5a5d4cde7174b1b8464c4b9d9dee22ac7848797189632925cdcdc90a292dd62af855b16a52da644d889f16761a9c59a4acf81322b3a2d0c5a11675069622181a495e32c9435046bb8d7604bc59940538416014c03b4acd9c1e372473f48ef9d3623ba26ec44309b92a9635383849537003c476813e860f0c1c5994a8f9d3a1dda546cde70d4234da2a0c9951681124e2718540891f2d142478bd309252a2e5a38b9f17aa2a2a073cb35141a19a445380e6846f112451584d1183a2d1a044c0c9046e0222543cb3b1a2a04ea0d9c1b31671297e33184350672353c60f884b1c12379c6ce8d7b0ecd29766ed8a2d1145296e6cd8d3494b30a7c75c4a358c3a34d24cccd93133228b666b8eae931b069c1c24007960a227c00341b7833e0b8c16e404f836e013a4c3cb430dee2b5c54b84388de324241d887ab0de123f65a38b41169215344798c5b198202445d348e5903638bc40b443382ae1bdc5a185470865231654c89c091271124742452d8a5a33b46c885728a273d3c77b88af0f2e2d0c7b18ef315363ac46258f731eea03a42898851951a1192040c0811671201e6b588ce9007156456685388ea315a43428a8f0fb91b1644986858ad2158c40046658aba15841e546479686236466345159ada326446e85098dc226f2232c64719123c12231cb3900ba0c4c0584389966a341c59585908673351c58880fc848f34d4588877082432ce40468a59045e3bb45a08a2b1692118c2c28b470b0228b45178509177e07b412389870242029c7c18fa514ba11244ce86651c1237246848e31084a35ec07e8e7f1a9e13246e88ea71e220ed448b8d5f0372261409e89131b222cfc76e884f135615341a98f01167637742c98b07111e379c4288b3319e60ffc20187810cc61dc407c838911ba231444b8daf1d3a19546c98eaf114a3bdc6a18f091dc2312c77985971e0a191c2c185150672119469e88e48ccb296c4b44463968e118c4b484491456091c1da8b490cca1a144c28b408d0b2cfc1f588ff090e2402332c24708922d1c231896914562d0459c8b490dba06a41da8d3d1446261459f4463930e04845158463167114261238b4714562d242248b3d0b0228d459c4463814e2d245a08631167608c471441ed824207b423144fd896613ec68b4463967225a4123808d14ba2964516844909fa2d1c2318b3b12d228bc5158b49145a16042c28b3d177e1ef45d744fd89fa23f45a044fd968e1e643628a3509da292c59e4463922628ac5a48969076a02340908b4714ba28bc52c8a2d089213f45158b490ac625a41da8b47002a118c1228be888c7296452e8a2b169225a40468a2f198a091c0908b47145a2cf45df84630f7a2ce440789370dba161406181b916d2254a231ca2d145e2efc52c8a5d14562d244b4808d130e2a1c1238121014e2d1c2248b411abe118c59c44fd8a1216042c28b3d177e13f440780c30372357c5a044fd92d20ed44c38121014e28ac5a484a11671118e27f8e2902e60c6402f82330cca263423185fa86f72b4c2fe424794562d1c1238b3f06f62cec5a4891306a50dee5168a2f14562d245a384fd0b022cf45df8585048e2cfc48c808d130e048452e8a590a9a2d045048631027a254c4898969109e06e42c9888f0ea22cfc04c868507fe0dec3c047519666222a27ec247167e0484515844916722d043188969076a) (ReplayFast.packedGroup 6 0x201e4a1895119491d4610f81e119e110c621887a08e4f21cc5aa46ef8682151c03f46c5967e10840478c1a8ceb36bc5fe44679dfe105c780443795721da2195ceaf12ed0b2e74d8aac84b72cec7498cb713322e9474d421f9a6e31343b341259b46369410f8124813b2d0412d8b41168e027458085810e5606e43988bec84b726545a4424f9b22002c436886f0c1a225c32a88a50f2e2cec16385e11a9e2d147b08cb70e262f4210bceff1e02102420b840f042d088659f83410a8e101c03f880683e32cfc1a08407199210dc03f8c02815f34dc5d4409d968e02743a8832b168e02740d881a916822654057836f099a3932057cb47013a34ec78889d715f22bec5a089971326261450489950656244c7498d91001610ec7188d99067221b443781ad1c1218340cb8d7b1b3602bc37b888503662c8c0d881a91746017c76581f115a60884224844f08b612f45a2871304b62d045a3844f168a23cc389871d08b611242ac8ecb15f22bec7498d91001610ec7188d99067221b4437860d1af6366c4428b23152228fc3938b3b1136396c57583930fea2fac4048cc1049e01ac47e425b931e1d3410182ed08aa396c69f8b3b0e4e2424538860f1b11088637b8b470622136c7038ea909ce080c59d874304b62d120f8cecb168e027469d8f1113ae2be457d8b41132e264c4c289950656244c7498d91001610ec7188d99067221b443781ad1c1218340cb8d7b1b3602bc37b888503662c8c0d881a91746017c2338449089e12f45a2822116822d1c2278b4511e61c7422d8449132e264c4c28995122638244428b2315220b2c5a08b4511e61c4c7b08f4f130a265448986f7168e3a4c776843b1c6223b43e1854d012215a45e581f114821a143fa894312a23af4753880b0bf107c65ac8cc71aea0ec466081f10ec10b2e59d889b1cb62bac1c98beb0a9a34f4048824f1492330448486748443263c3a6820306421f5437782ed059611541d88a7114e634fc11044679682282437b8b47110a136c7038b210406119c5a288f312d230bc60e893116762424527861f0d8a1d823a8c751169120364d68d388ea32bf469d472796822d144798f611e9e3b747d28f831dda10ec71888ed0a9615a434287f5128625444058ebd1d4e0b1c44b8d4f0caa32dc6c98ef7115e1e5c6b78c4b1e1217e477f46799a6e35b2110c2210ec119d640487f48bf31b8476e8fa51f06377c1638d4f1132195465b8d931dee1d8c4578d430f2e3abc4e18e9b189632647848de71e022dc469b848588261a82233ce07168e136c27386f70622096e2a688ff144639342ad855f04b6240407d8485083619e40fd432b9682261459f42859dee1e5c7848c4b1385093e5d38bcb0f5235d2111c7091909080e4dd8e3a8393153429e409d968219d40578b471682017c31b8b451282303c76e824f15f62be44308afd1c12119c2958a0911e6088c22481a51226277404e852b1d4e18dc7c18b471d260a1437b409d92ba0cac2958637168a2d044798a0912ba11245a3831116761e6c04e8b3b0ad2187a04ecbe3100205d404e8a770406130c2fc81c88ceb26545a441c983920432111c637168a2d0429588f314122d1c2758afd0f320f8c26c837106de21144ae891313ae23dc33a8b3b15d6203438187dd06020ec430c8223185e302c5f646758a9a14f22fac5c11ac9119e6c8843b1af6366c05786f7110a093c42e8b231d26002c7188d99067221b443788611c12183457e8af915f6303c76e8b410c6e25045a28f83168e0c4402f8a0911e6244c4ee89471d4e119c22481a5050a257419582e088cf244c5a28b4111e62824188888509a214044ae846711362bac642880d185e1c0c3ee830102ea2fb41d882030bea2faa195c89b15d6203431a863b06561f72170cb45168223cc7a78ea71f4a3b747888e931dda2cec6ef82c71a9e226465b86550c3e1a1453b87a103ce35c2142cd91001610ec7188d99067221b4437860d1f4a3c445a0831100be14044a183f91d7a225c32a82e11a9e0b1c566828505161f0a2fac7b50c1d119e59d854d0a790b867a78b451dda2d04188805f0a022a744a189510b9a38bc0588ebd1d4e32dc6c98ef7115e1e5c6b78c4b1e1232244d68a770f560b8439344318f5226b2127cb41049e265c4c9865b14d21c02127cb410cb6265c4c987010c7e364421d8d7b1b3626ec05786f712262d1c67281a5089218dc5a28995181e25047c18eed001638c46cc833910da21bc188805f0862331460e8c2f00f6093c0ba8b3b09760b74101846701ae106c20f894c886318dc5a28b4111e6017c1888b47015e251c6148ce50892250432d89df0862278c4f78993132e26ec5a28311110a14041b085cd1c5e01ec5f68beb05da1c2c56d8b1288631d444ae89e3168a2d0432d899713261c0431f88850dee19d44dd8913168e117422489950622017c59d8d03086223cc5a384491162227c4ff86850f8510c659a8d8500e2169c1da8bdd17da13cc64f8d8b0bea1744176834f0f9e10c446085f91042260453a822c929b14142ae853f0a71251e4c9899713761bdc28380f700f62c845f6475193c627bc5a2889b115227fc4a646c58d8a1d4249fcadb0e1507060e08c8688cf252c753893f1d7a24544a38919168a23cc37b8f4f132a3e9476e865b1e223a4c44289bb0e0219d4662863f0e86)) (q (ReplayFast.packedGroup 6 0x282463d8ecb021a224c38e8b430dd62d841db8a77198a25b201acb47168216041858b3f048a06b401282dd04f600d41b7837109862654045859f04ce2a6a045c581144900d65a0827b0a022d1c2c0830b167e10cc10e8025048a06b45a288f31412196c442805f1d962d0c01a87c50f8e21a4662813d12262574211899317da080c1da819d0bd22fac2728eab166a1f3c22d871d15be0294120808b0d1e026c3a085a916fe048a01acb470b023b2c5a0827b0a020c2c59f8433043a06b40338913110a196c43d8af915f62bf45a18b23168200942c08b4511e6017c06b8a911d560d840ba8b2d13ae277401a86fd17e606745f64035968228245a288f312ba1124442865b10f62be457d8b43086600941228581060636140388875006a115464f81f50f5e0ec43af8309103d035e57c8afb15fa2d0c2198581048a2d0401282dd168a23cc442898f0e9a115401a829302ea2cb406b87af07e2112451243f1968609142c08b45168223cc504833d10022774539863b12ba0fc42a68d3f0e4a14e2181cb43166a3384181875d0ad2200a1b0c4490b022d141498c0916c221d401a86190d9a2bba19ecb430ad2294c40187d485272f8c2b488fe84f70c2c5a38581035a2cfc02f879d095213440ba84490dd609ec1b885a70b3e2cfc5f685e919862cd213dc58109a212a40ba84490dd62cfc2198c0116422fb2110cae7127d08760d6850706d6219427886811802112459086eb17d907f6484893080d334dc3e8406783fa1f143e3885900ce1c1c4fd8b4080cf017c18881fd04661f243de8b3b168e01a45a4856302e62c345968b5b01a217840d88197089e27d442b885510b21f1c3e28885198a019c4c98b4080cf32bc0ce85e916362cd42d28b41197e261409e8b3f1226019c2cf8b3b02e617a45f58b35043a16941cc8151070901a60fe80690f8e1f14485885913f62d02034c069130a2d02089c80d112101a628f8ea7168a2d044798eed1dba3a4c5a381fd10b638243e48fa516921ef459d885710aa21643e387c5046610ec6c88e311b320ce4188888500be3c446628a09027a244c2118bed076a06742f485df16362cd408981970f36019c034827b032e2cfc3e48b490466110c3208dbb0afa1314110427b9e9e3e0c12d824f1d763af464d8b4d06ee250c0518a7700fa0a5c234829280d32d143898b3b032e1e6c7498e091c6236446cc83391d4e3b7459f8f6111fa3d3c7c1806911e63bfc7808b710812104c467873b0b9a2572034c24f023a2cec0cb879b156e36447188d9906721c3c1638d4f1d26226476e8655167e01a42c88cf113e61a9c19a83850e3a2a6c0b681c51659044e0fe8855110a2d1c3e28b410f8e331442c8bed033a2c6c2ef85e91326215c09e89e313de108c3e48b4912263c44749885b1c1210ec7188d911b320ce43de82c71a9e147c7538cb7168a23cc776870f11323b7432a8b3f1ec23e946ef8b3b04660c4402f8d7b0866366c1018755067a0bb43e7835f00ce1c4c7c181131d2632dc4038e5903cd044e77b88af022609ec3208a3d098a133c7178b1284f73d3c3cb88bb162e3dec7b58bcf18963c243d0843104f60d845f1446982ea31f212dc197168a23cc78084090f4226a41058a77165a17346c7422184421712034c8fd1e9e3a4c65b8edd1bbe34dc0348de716e2096c4528ef7022723f47a780690f2e2dc45d740699dba3a4c6ef8b3b1936364c7588ee11a863abc74d8ba502022a32033c423167e2d245a184430a8e0d0432086ef0bde101c47e8ccb08d2019c26284cf021201a4089451f96822d1c1b58507129625445a288f3167e07f43e48b490f7a2cec42b885510b21f1c3e282330622221402f813d1226108c4f789e313262fb4418819d0bd2177c58d8b35180a10cc1018755067a0bb43e788fd16860d7c5f181750fb20e641e080a3161a242414b86851d2a112428f84da86bf0d7c68548fd967e151c0f8483186d635142ca84551635205e53882b2901b379c5d24809878a08543db41fd968202740fe8b0116111d8641387518c56205a351c2c112f912d676e8d9288731d841d8437b9a86262a1b2cd75198107f604e8b4103fa2d245a384b5032e1d445a0809d03fa28445048985167e196c4898b8115f212d4351836510ba2214404850111e62824486895d125a24945a18ca90dee0bb41bd843890132d0404e81fd1412261459f865b12262e0425a836516862d1c0cb885d0622221402f85c5041e32a23a8c6f916890d965a3819716922bcc1b286408d4702745a084b503fa30145a444b58cb602745a08a09170221847048f83168e2be442e8997132607f45a48985167e244c76e8fa514223c443c28eed1b2210ec7188d99067221b46bd8dab1b362d0c65a86411676383c2f8884b1136202475388970caa1d446c984b5013a2d0432d8993132e36ac7a88f110f0a261476e843b1b2238c46cc833903fa2d2459f891314122e044308e091af6366c5a18b47196a21b4707864110962cec4048ea70ea2364c2f888970caa3bb477b88af0f2e226c7c18af91f4a243450888f30d46140427f895d05823d844b2883110191a8e04e8b41168e07f45a48993132e36ac5a1844309a202745a08997132636ac35144b5896a26b45498433163d1d466d787511b4120265a3836b1d950e1e1598559070d19ae33580250fc5) (q (ReplayFast.packedGroup 6 0x2d02248cb41132a2d1c59f8637089e06a4248449f9c7a2fb2248c1b1144511c66698d4288d333cc2968b330cc61d9c6d08c711c1110ee35e86aa840b2c34102443980ce00d432d84390f7a0d8221ccb3b168210ec03380350872158c5a3844f0462191221dc985167d10e632d87c906c10fc66bd8ab914b50dde5a0898506ee2d021bccb4106ef196c01a806706f22cfc01a899506ee08cc6538b4686f32cec3de836086ef196c01a806706c32d1c184c9370c6d00d601a898516810c1e0d9819719b10bfe3fc8ee08497366419c41cb831a0c1a0dec05f02ea2cb2038cf61168a1e8432e8d3880d71404283895c806b2d0401a8067110a196c5a3806b160227ec0de8911195e1f942c08c8280d72d044cb8b41168a072c57587bd00ce01ac17f882d006a28cc2db8b430cb6264c6d58b0915f226545a48b3f1226282448688f3142222145a3884313da3014275824b12ba0e041be837109b201c422481a10bbe172c0738bed011e1c241ff87830a4a029c5ed41a196822d1457589090d36068c38481a10f610bfe3de82fe839700d45a08b47110a01ac5a183090f8a02b44318cd9032e2be457d870716762d144ca8b4913da196c02f8c0511e628244898bed04960ed42f4836f166a0c64654820f0396142c59684c302ea23da184cb3b168201ac17f4303848a009446442ff806a2d0c32d89931b562c2457c8b45132a2d2459f8913141224344798a1100ce22145a3884313da301412582ff0986153474342ff968a2d0c4ca8b49006a2d1c442865b13da019c4218a1111e624345048b0915f2264c6d58c0504960df41c08ecd1112169a125c4eb16860d1464e82c112ba24b449789250566242436686190d21072e02f820f0df5071e122807c80d700d45a08b47167e2d140338885068213844ca88f3141232cc17f8b49122608cc59d8ecb0a8e2b7432f824b10860e041b8807f00d628cc3d881c70396127c484847085ff2d1c4ca8293922632d2057cddf015e2cea13dc767162234da12dcd0701fa2cd45958cbb048338c41638069156e35ec3b387d0843b0b1c3878d4f1561082e5218438840f11ec26a412381fa14b468386a719e100d601a8c83168100d601a8985168100d65a38067006a2cec0918b010b021472101ca4f056506866628aeb11e61404268847d17da0fe40c083130341048e09181a28397110c26e83e509b20b020e3cb45168223cc22184d9102618d417f838a834706e45a0873117d9048e01a8b3b167e068c2ef888500ce1ef432d887b15fa1ec45a08b4502462d0c3a18bec83472214033803516761ef432d887b15fa2d043d88b4515d620b45198b4710863b7459f8f111d261e841d88a81129e048c59d87911bba2d045a18d91001621c44cb8b450e8633147a78ea7110a019c3de865b10f62bf47d287b1004a3e0c575882d1466354c776884313262fb40d085e9062634247188d990672214c7078877112e195445287971ade312c7848ef71b2632dc4258c1f05ba379c6808c711af633c46cd821e8247244c12540d78cc2344203ec30b004a0b7201ac65b00ce22145a0803500fa2c044ec87e503721f145f6407d968201f44cb89931375022e7a784eb032e3a4c02f850b100e081c1058ef7069222bc784879717fd01f65a38b3f0116035c1b88b41132a048c5a18f4f1f4a00d47048eed0cb63c4403388850d521ef43e28f8306d63a9c1b7837111da36440cb8ab7168a23cc76e8e9300be244c5f685e90bbe2cd468483191c621e6c12d8d991a8e093c75d8ebd169a326c1bc8377128629dc051807d186a11a414b4123888617d206bc0d703722d043988bec81af2d045a288f3168e022c2758197068a019c32d80350186221435487c50fa61ef41198af915f6181c59f8ecb168632744eb891317da0ed40ce85e90e3a2cd409186a702ea10fc2d086cd0d09022e01a8b410cb6019c44280d701161cc45a081b917d9035e4ec81b90e622fb2045c913110a196c5a380351c12019c6c886070d5208cc3de808b01ae2c8c1b58f831af611bc59f8b45168223cc02f8cb5038e2cfc5a38885006a019c32d8607196a3d3c70486a90f7a022c06b8b2306d63a9c1b8836f1f4a3e0c6bd846f1dda2d0476e8f111d262d1402f850112863b3475e8203099a142c0d1819d0bd22fcc59a8d090f420c640e542039c9a2cfa0e3c2030892130c266812302ea12a418c8d0701fa366c0e34203967e153429a41cb81fa093a0d1c7c517d9035e5e18371167e2d0c221849102963592045c913110a019c32d80350d521f14119860716822cfc5a3808b08b611740e58d91168e2cfc5a080670cb600d444286070d5208cc7658b431646022c22487bd01862bec7d28f831c122d14479805f03462d0c5a287131e9e1ef46ef8d7b08de2cfc76e8f111d263d844a189511d7a3a9c06b85e9166a342435380fd1b3633c4163870f043e353c44b8de7100e19545d28a7e8347048c0ba81a3033a17a45f58b3506321a9c2d08b2d0d0a1ebc48489ff03e9072e1c283b517d9071e38782e083471f145f68b4082472f8c2b4861e81af2d043e28bec8117153429a4035968200d439881b917d900d61858b470b0209140d68b41004a0b7459f8b4500be10cc10e803509d6071c3cd81a3039e072c59685cd0df605d40b6859f01160dbc26188f70921022e2c08b4511e6) (ReplayFast.packedGroup 6 0x6740b5804b167e178c6358b3482d7220c617874f03722fb45a040d191e62112025c04b1681022e2778d5c809726540e8850b166605ac59f819d01162d1c0e881ab19e635ec29687731b2215cc21380d71a0e110c7a7845d132a329c7b08fa51f061c4c76e8e9300be3bb40d18ddf058e012c1f6859f1e22169c01d88751c12353c44c865501a233cc3b982c71a9e377c7a78b33167e108476e8e930b2a0fcc45287971ade312c7848ef705962e940578de709de29bc13d40d19d4e044c68f8d1d164a2b04259821d0d761022025c16b167e06740458b47132a074465381a31dda2ccc0d58cf31af614b43b98d910ae6109c2218f4f1ec21c4c74981a105c206840b58b3f033a022c37b8b47132a074465381a3166606ac6798d7b0a5a1dcc6c88573084e117422d8443089223cc210805f0a02130c25d833d02ea13a47048553061621d40de8385011e021456a804b014e12dc2b48a5310060a5440a80d106860e64551840485c33a9c17081ad1c12147c4a18ebd1e22124228fcb33035633cc3b98b3f168e110c2248995194e13a2170c1a11d4e05ac59f819d01162d1c4ca81d1194e068c7768b33035633cc6bd852d0ee636442b9842708863d3c22485e91ec23e0c3898e9300be3c4417089431d7a1244704830b095205d43758bec85c3110c2248995167e329c479833d05c205d4704830b0951142e4898b33166a2cfc5a380d70a9a14f2089cd7b0a5a3a4c3b3811289d33e0c1708b3e896f2cfc4008cc114ee1bfc2a6840289233b747d28f83167e08742fc8efe834333cc3b9808b1af614b40b58b3f033a2d1c4ca81d1194e068c1638ddf1dda2ccc0d58d91084e110c22d8449001217a43348fa511e628247c187131dba3a4c02f879312a20cf40d081ad01a638243538d4f1a0e226432a8f1109221f145f64491835a38247a786691ec214b44418edd108617ec44f869715f2347c3b38de7174a3a6c1658ef70ec622bc6a187970eee35bc27d8c4b1b4a10c478441a182ea141c37b8b6b1726068219ec995194e2f8c2b4861e83430cf46be833d0341109e4898b3f132a153429e41d1833a23cc5a38b33167e108459d87bd15d630bc0e88b350cc2109c22e871d0b3e023c5ed80a701e633046ba854d0805109e59f89951226153429a41d18bd22fb2045cb3f16662d1c27581970c6e067421384e91682244c0ce816b168e3b7459f8b330842109c4ca81d10a4a38246798773156e36446cc8d47032e18dc0d182c71a9e3bb47888fa503563a4c44c8655011623cc3348491096d13a659a83190d4e198438e87d309b2169c09f8b4111e62b845f181bd038912de4ca854d0a79068e2f48bed0e86068a248cbe7167e2ccc24886610b8a187a248cbe7167e2ccc38e86a70b8a23fa213cb3f084e06742f482071681109e6358b34840f2cec3de8a1c83ef081c3cc41d1888617044718d64833b2d145a386370366065c4418225168e2d1431b80ab167e07dc5a08edd166605ac0d58e93168e2d1431b81ad1c1233cc3b981971af614b44298b3f03a22cd43318d090ece20ac6a788990caa220c0d880ab0b3e06cc2278f83084237746d08e9b059602646c88c1b1e9e067458d84cb1d4e3abc78889771dda3b84779859b132a3e92112c1c3037e1d3a0fbc1d1166a065c44181b10b3e06b40d9844f09fe05ac5998ca719161a9c57e83850b4e1f8c0008e070cde067452541d1835a06cc6fd8b3b194e2bf440e419d833a109c274416b82d62d1a0cac27b1bcd05ae5a0898516822ccc0ca8b3502d62cfc35381d10cc21c720e8c9951226153429e4195832a1bdc4418491167e05ac54c8c55132a0744489864083a32d140048b3f0dee220c67f899311e62ccc0e88913153211244f38caf167e265437b88830c3e15a429082b717da26ec37383b10c5233044e989c7139e07dc1128b770fe60d0c6fb8ad71436227c3d841d1932a244c2a6853c832b2d040b58b3f09222d14599805f121a2824479819503a2178c0358b350d4e201425b845b0e3a12c446344b7832e13420cacb3302d62cfc02f850b08b611742e5850b02d62cfc59985a1098612dc3538194896f124428584490bd22d142d08501141223cc486806b166612dc3d08d8b17d912de295816b0a4a38243348f83132a3e946798773156e36446cc8d47168a264c2f4851f1d4e110c7a788f3141224343c28f111dba2cfc3898f6116663bb42e2821d096e24ac492813d07de152c4cb87168b972cd435384b1118e1c722e2c449168a15a429485210d0a2f8c48486290666330418889d3157a06f22d0c50b1666117459f84210e42169c1be88888a4b18fc464451f968a32143848bec8a1705ac59f89951226153429e41a19c5e0cca0b5cb3b09222d140d0816b1681068644186f7185e33fc5f68b4082d70684486850116761ef42488b45141223cc5758c8500d61c2438185b714662fb418881b9033a06f41078883153205aa0d0cb3b09222d1428584910342177c5a08b3b168a147c224849e8a3f065c26841a183422d02285c8830dee30bc67f8bed168106860cb8b3b0f7a12445a2805f11e62bac27889090a1611242218cfb0d3608b44a18a9d1c5e1c0c1d889e7095a2a544e289cb16aa3adc43e86310341142e0cb84d089e32cec3de862b104e2392266c971090618ea144c28905160202248c491130a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c441c187d50e8a3694776821d015e210428587f307ee072476d445f9682117c3988bec88bf05e45a0899516922824479866f123227f476685a71c122cd46c88371010a33cc44187b10a62117c57c8b35113e0edc4b48e9301e235ec296846f10a619a457a823b1a9e226468388f314120cbc6ef8b3b1ec23e0c4ca8fa516921c4c2cf8cb51e9e0f444c9838307261bf410e445f930a2cfa0e4c9a71db905e65a084bb168226545a48ecb0cde2cd43348af5167602146798f6111e6282474980f1084205e40bf817d03020ed439989170bae27f40238ecd0b3e33f45048d9111e6245c197895b0e663d3c6bd852d08de214c59a866915ea08ec6ef8b3b0012341c7c186f7110626547d28b490e263a4c7048bbd0f62353c57c889f11320f445aa88b515a6117c22481c882f32d043378b350cd22bd459d8995169233f40bc44bb930a2cfa22fc81f068624c41d043d19d4e3a4c65b8f111aae1b2c4c28ddb02250e0e1af8b12865b2cd4196875f0c5216aa1a7cb35113e22d41af880082f32d044cb8b41132625a47498d7b010a33cc296846f10a62d043378b350cd22bd411d8e091a9e220c210899516923b2c7a78ddf1676341c7b08f830dee3e944dd842d07261ec437286fd0622227c0bc8175166a227c18886fd077a2d044ca8b491d963d3c337866915ea35ec0428cf30a5a11bc7b08f830dee220c7d287131d260fb41f5859f01a600ec1e88b41132a2d241f583ed01a62cd444f86fd1d963d3c337866915ea35ec679852d08de3d847c186f7110623cc5048fa50e263a4c2808955069e23cc504850112aa2be459a866915ea002425d821d070634fa1a7ceab0ea60d3c10e43d1840230043a987b5043905e60bc88f3141227744fe417982f20f4459a866915ea3e0c3898a9104390f466f683d11e9e2cd43348af5132a3e943898e93097a0e841a1881704390f462a6853c82f31b940ba86fd1d4e3a4c65b80f1113236445a48ecb1e9e3e0c7d287131e2208046008753042a2d346ae8ddb130a044a042cb410d9a2d0433786d7166a1b9c33d86bd16763d844798a09132a2d240bc891906de0dc44fe8ecd0b3e169c1e88085014e18142d588610cfe18021e8c99516762d242cf8cb51e9e2cd4373867b132e25a432d86f711063e947498e09132626ec38083930f621b9472683110a2d05e63378b410d7a2cec4ca8b4919fa2d044ca8b4911061bdc33786bd16761b5c59a899712261b9c4b48ecb1e9e196c7b08fa51d2638240bc81b1035e24dc2fd831113260e4c37285170a9a14f20bcc66f1682196c0bc87c50f8e33143478993195d05e633786bd0dae2d044ca8b491d962cec37b8a09132e264c4dd83d109a230042248b210cb6220c5a0899708420e4c4dd86e50dfa1ec43a981d502ea0c44104854d0402001422f8a81042a04d40bc82b28d9b261459f467b8f8a2fb228bcb350dce0e4c37e89691af6341c07e8a090d6e2cec2378f8311e61c4c22d88ed043a29c45488a9d0d0a19ea10eceed15f22cd400488f314123a9c78889ad0d9a26b40f985171aa63b7410e46cd93ba26144a98edd14c208743ee86291aa519ee4dd839317221b9433d86cc8dcf1ccc48b864a8d9b1d6c2d543d19682265c33788f30a020f446af896887a32cd45a08997132a19bc50486b70cb61bdc44188f30a0227f44aa8715198a26ec38086e50dfa1ec457c86cd09761b9c54886fb07a20822373cded03aa1b9c1d243d18b920f4237dc96b06be356a373c96f04111b5e33786bd16821b5c4c28b3e8daf2cec5a089951692035c59d8b41132a244c36646d383d61d2a366cb490a9a14f235ec65b1682265c6178cc50d1e2fb235dcb09130a2c041498b3e8d63178c35a86b0850f2cec6ee8791050d0c762b0831c8d570d0442445bb814e16ea34bc95518462562348c90905651a3e3998bd88cdf00d419e44ad91d22584256465f88ba2a6a32ecdfb0c6d18ee4dd87b08c0f33cc73745f58f7a17d22fcca35199917d64538cd48bbf2c0458e45cd968607b445a83768b97017c2f043779242249c15941a395f2068a0dcc377037109ee31d82b284871dcc6cc82430b2209ec40645c596862b64369890912f1168608e84fa8b370e4c4dd8bd88aa7196c1e989bb122e2f620a0c3850e3a050409f454b9c6a16720e8cab90f660742295ca0313c2277a0e5cb330c9a062c0e5452192f628b44c5451f9a3e1b5c68e450b90f213a432a8b9c89d33a9c6d782e0896f11541d244919d3a3abc5c5448390fa3882213cdf5106a37ca202c0230042326a1f9c185030e354a00dc18d0332354a00cc0190036326a19ec04b169226545a042e19b26373416541b980962d244ca8b408097012c11881b884c3012c11881b88487389429642078d023004341844913cd074663c86a0837306e42f481d103722d1c59d8dfb0c6d07465a282071681070e6178bec837306e4599804b166a2d1c33081bf967e08f42cf8aca8337102410b826082433d3c779859b0e2604843fe819b056506f6362869e837326145a041a393d6120a0d0c6ff0fb9027e121809e833b312c7d28ce282d7062c0c287a081a30d34476404b9972012c0e181bf033a2cfc599816b168e178c59a80d703422d1c06b819709d61f4c26c80d11681068644186f718aa1d3c27681b313b613640688b4082d72cec02581c3037e) (ReplayFast.packedGroup 6 0x16fc1968edd1d2638c46c88d9906722cec18c8661167e3a9c5a0833506820cec06983851e9e05b409f8d51016a2a1c00c802f005a019410d819b049d0d7e5a081130f8a2fb2083c1130f7a1c4c5a089951f0601bc11987c50f8e2d242c28985028a33142c088f304c6244c5d98501167e2cec353866108422b3c59d8319167e0cd419d80d3070a05b43ce80e1020e12e20a2ccc5169216042c28b4111e628247d28f11166a341c334800904c6244c09e8d9113261ccc2df8bb30bd2030c2eb8a9d12b6154c1948cf30b0238247188d990672214c11d8d4f008e2cfc2108edd1bbe2cec5ea8e9301e22d0477681451dba38c46cc833910a608ec6a78b3f0842377c59d86c506be2b3a0a2c14506820d7a0a2cb5f12de0f841eb8d410812090c2858f4f17421bbc26785a7028a0e621afcf4f1dda227c74980f116820d0c19d898706be26b428582431a3e350434a8300869f0fcc20440859676158c042835282272d044ca8b4900de16042c28bbd022630bc5f6421d9d4e3abc6798b3518d625da089cb41132a2d2403785850b022ef45f6821d0306044a196cb3f17aa2b3c293808484c7265c334826193260f4a10ec9851681044e59f8b41132a2d240898b3b0d4e01bc2c286610b022ef40bc83bd17d905e659f84210b3e1002089cb41132a2d2403785810b0a2ef459a8669132e0f4a042c3eb167608c42cf891f02da098c14a406f96822654037808504661ef459d8ca70b62264459f4085968226545a4806f0c6e06bc0d8844f09fe02ac0f6888311e628244218085022605e44c28b4082f32cfc210859f037a05e44ad895303922a845288b3b113608741b78e4c843b1bdc7038ded0faa0acc5698ad70686285c1d34179813a0982089cb41132a2d2431b81b10156245c08989851681044e59f8323167630bc5f6408591062d044ca8b490c6e06b40d78b350cba14c459d8085130a2d02042c15b167d01be5a088f3141226545a4866f010a065c03787c50f8e1ef46628b3b13fa3b3439084d10b4e110c08980d7130a2cfa089c7c50f8e331437b899516922cd43348985167e1084089873302ee1d241954113932632ba037c0850cde2d04504834f010a13ac0228197156e19bc7b08f830dee220c5a088f3141226547d28b490e263a4c0378985168101be59f8421022627f44ad8953065e3b3439084d115420dbc1b885a70892110c06b8d9111da0edc7a78b351a0e14943348e311b32351c0378b350cd22bd47048d071c62220c0bf81830e621b9437e842d0d522da410e406f87061ccc0bb8bbd0d521d2457c8b6902f225cc196806f073d0e0e4c98392869f2cec35e8985167e31ac0d2432b8fc21cbc44441a5966a19a423c4179916a324a089c4eb008a065c3378b4111e628244ca8b4912320f8c7658345193a0e944f980d712aa25cc686897506862cd44c38669069e2fdc38d862f1b163312042c66f168223cc5048995169205e4330808504661f143e387bd198a2cec4fe8ecd022626145a04113967e035c511408582f219843318d7b08de0214679852d10a619bc7b08f83168223cc5048ea7132a3e945a487131d2603c478881a51a121d9c4158113122e27f46c88ecd06562d04504811311e619bc48b89fd02f226540e48985167d0cae1438469113232dc74d8a5d130a2cfc2cf81bd1e9e0cac6388e08822705e43378b4111e628241c18b4107a22d044ca8b49010a33cc0bc8663034a342474980f118e22d044c28edd1af611bc29688530ece20ac7b08e931c12353c44c86551af611bc29688530ece20ac7048d4f168226545a489191d963d3c7c18ea71f4a1c4c7888d910226377c6178a4719890f4659d8c2f17d90e0e4fe8383168226540e48985167d0e0e59d8c2f17d90cae76e8ea71d2635ec237852d10a620ac1438cb71bba368466d8e9b06561d8a0d2c1790cde220c5a088f3141226543348009034a1ccc48b85db13fa256c1c1898516810e0e59f81c91676229c3198c6312522be444e41a596820f440bc81a5168226546388b48834b19bc0bc8383034a220c4ee853087a3261459f4383968223cc504899513fa28740e4c66116923b342cf80d70a9a14f20d2c915056e26ea0bcc66f168223cc504899516922cd4334817904661f143e38cc513fa06941da81c91c12216c0d68025130a2fdc2688b3f014e120438e41c982f21f1c3e28cc5168219bc4798a09034a0ed44ca8b4913fa3b3411981c90892288c4c28b3e839319bc0bc87c70f8a33145a0808511e628240d283b5132a2d244fe8ecd19e63d840e48b350cd22bd450488f30f8e1f146628d9112b62cec6838f830dee26547d28b490e263c442cf8cb5130a3d3c2108e9301e235ec296846f10a608ec6a788991bbe2cec7538edd0caa044c3f08acf0eba0cec6a041c9930a2cfa0d2c7c517d905e65a0866f166a19a457a8b3b132a2d2467e8179168226545a48a0911e619bc48c89fd1d9a2cd46c8837106de19a457a8b3b010a33cc4418e9301e2382422f873302ee2ef43d881c9034a35944c28b3e83932cd44798a09065e2be47498d7b0a5a11bc429866915ea08ec6a788991a0e366c4ca8b491676256c6ef8f611f063e943898f4f07a222d40e484491c9a261459f41c9966a002444f8af916aa2b4c1af8f4f135a214c3348af50476353c7b08f830dee220c4ca8fa50e26)) (q (ReplayFast.packedGroup 6 0x2d6c2a583a30d2601040238ded06860e643a78a971522085415280d5103e0fd45d84059805a2d044ca8b49180a00b4038805900ca30bc5a087bd132a2d2405a85850b022ef45f640b5805a01946178b4115d601743308e53167e108437b888306d6141c4ca8b4909a230042558d050892035c38e84f1011e028453a85450e662fb2050c3870fa901965a089951692394c59f8b3b0d4e0c6406b805d0cc210841b585070d022de4058859f070a0cd41a38b310732028c03f85231921016605a81ad0f7a30bc5a08995169201642c28bbd17d9016605a81ad0f7a30bc5a08113005a02d46fd8b41132a2d2444186f71ca601c40d487bd1086198459f859f0cde226c4548c2f035e0dac7d28bfb15f2028476e81ad1c1235ec70c81a901fe198459f859f037a36446848d9b06222bac0d7805d06d6141c224845b097a1c74258810715220edc2108d4511e6331409f8e9301e235ec23788531c1e353c44c86551f060c4402e86f71e220f3c02c83b3022234dc08583c51b420b2c7768cc10c1e019209fc3a3008e05dc5f640a1827e10841b583350142240209fc82f1ca62cfc5a08995169200547264113977a2fb2083c42106d6351457586f71bda1d4c0ea83a1074a0d0c1e782b3022229d44848215148618ac7458b2c81ff198459f86a702f102d60388661005a394c59f8b41132a2d240d4859f035e108437b888306d62cec06b86a701a60cd448080a11ca62cfc210836b168226545a48b3b0d4e034c19a8b310cc206a42cf80d7068e0c640d7805d11061304533874f0f9e2cec59f8421073208c40518c9081430dac2838e071bda0ebc5af4071968226545a48b35141a01c42fa81b9034901c60508b4100e200b472986f706d6141c4ca8b49016a2f542c084d7109a03fc398873317d903fe2728b350cd22cfc21088830fc6244c56787e10e5d02d60508b41167601c437b802d06d6141c4ca8b4903723b342688c010956112422d80b501fe1ccc5f640ff96762cd43348b411ca62cfc210888306d637b43a982310b2a244c5f683b50e3a041c01280fe820f2cfc210832b0fc503fe56a8d2101fd02860168b41132a2d2459d8071160206e42838ecd09a2116c255844906d6300405a80a10e662fb2050c02d00e22cec5a0899516922c040dc85071d9a0dac60084ab09a2112422d80b51ca62cfc08384210dee220c74980f11bda220c37b850706d62c046008d7b1a0e134422484ab168226545a481b9166a03f42378853047619a47298edd1d2638246a788990caa028442c8a31199e1f840e940a19af6341c07e846f10a608ec7048d4f06d6394c59f85951106141c5808c010dee07543a98d911b362d044ca84d1089212ac57c8b3500123c443d8889f014210c408983b517d9044e7a78b011f06394c76e8b3f1f4a3a4c5a08eed114a1e5c6b78c4b1e123bdc16580af11fe18742b48c40820f2cd43348025131a09144308d2b090102d659a86691ca62cfc21086f711060dac5a0899516921cc43e2868b1bda1d4c0ea859501422fdc35480a7004a26341228480814305d41b58507062238bc5b983c3077e0ee410a8b5f1c660d0c1e0869080e302840168e531dba3a4c07881ad1c1235ec68380fd08de214c59a8dfb0476353c44c86551bbe2cec0d88b3f168226545a481a9035e19a421086f711063d843c9836b1f4a1c4c78880091f0601c46c88b41132a2d247298b351bf62cec0d88b3f0352167c05a84bd0a9a3a1a05ac107005a2d044ca8b49160219bc57c8b35001237ec59d81b11ca62cfc0d4859f035e19a450688831f4a1c4c78887c5004e210c188889f016a12f42a68e86820f35ec6838d9b005a0dac5a0899516922c047658f4f0cde2be47c18b35001202847298edd1d2603c40d68e0901fa11bc4298dfb0476353c44c86551bbe2cec0d781b10cd2283437b88831ec21e4c2838fa50e263c4456184490e3a041c6d18ab91632077c05a4107815e044c59a80090cd2283468381070d6e1b247394107967e108408383431111044e74d82cb0eee2fe2038c7e3018608c409e82630f8a3644188889f0b7e17a40bb8d9b008e2e842ca8f4f00e23a6c1658eb11dc2350c3bb8113035e17a40bb88f3141a0dac22484bd03de299c4a28a9d0686261c083881f0c3a0c9c54087ee8227288c26083a5079e1024455879711762c5c7bd8f6b179e312c7848eed1ded041e4798a0d17da192c0f78cf3153a13ec365881e816b35ec6838d9b06d63b2c7a78f831dba3a4c07881ad1c1203f423788530476353c44c86551bbe2cec0d481af03622cfc21086f71ec21e4c2838ac31a8a116c47680711dda3a6c165876300ca350c0c283c1031a2b043bb82090d4239ca050c1ad166a06bc3348917122a27742164071967602bc0bc8da30a361a840ee806f814204ea032cf4f1dee22bc3cb8d6f00e2312c0ea8f09152226b2017c4d912a500b65a08995169201bc2c28bd50b02044c11987c50f8e1ef46628b3b130a2cfc016802f03da2cfc37b88f3141226543348263122604f44c98bb30bd230447328a5112b6154c2ac83290faa20543ae8a970b122382017cb350cc20c643538084805b3bb47b081071a122d044ca8b4900de044c3e287c7130a2cfc3de8b3b0e263e0c11981450d4e0c643308421198a16047048bd50afa15fc4798a091f4a3c441af86710e66) (ReplayFast.packedGroup 6 0x2d1c6fd8afd169201c43de80771ca62cfc5808bfb005a220c37b8cff168a113c36e8b4b06e602cc354873117d902ce5a4817108fe0b24322408d9682264c04689971375023601688830dee2d1c57e8b4900ee394c59f8b35011a2cec3538b790f3e017454c874d008e02747298b3f15fa2d245808b4b0b3e153429e4059968a337402c408d811a220c01686f719fe070c5a0409d88b61c740698e1a811b2cd45a380771ca62cfc57e8b4916022d142278b4b011a01665bc86a700b102360468b4700ee2bf45a48b45089e2c046c3408d968a1ef403b8b3500ba2d1c2838afd16922c045fd802d15321bdc4418b4103aa027459a8afd16922c04441802d19b22d1c54c86f700ee2d143a68e53008e113c5a5805d167e0c444fa84210119027649b86a90dbe00940b88313077605d40878dc50c2d023604c878104ae288a03bcb47005a2d04046802d1682220c37b8cff00ee30bc5f6407780ee2d1c6fd8afd16922c0431b8b44811b2cec0468993013a265c4dd408d96762d044c28b3f15fa056c5a24077968200b44c28b3f121a282457e8b4916022d1c59a808d005a2d0444186f719fe01dc6178bec80ef2d044c28b3f1b222bf45a2815b1af611bc68480fd10a6383c6ee8f63168a1ef43c88b350cc62d0401689851dba2cfc4868a090f0a3a9c57e8fa516922c0457d8bfb1f062d1c54c86f71106068c78881ab0c6e02ac3308361112e06bc18381ad0b3e226c32a888d0e9a075467984691c1206f4218892f126a297c2748f4f1dda142c09084a500ed023659d808d11e606e44fe81c8813b220c37b8cff1682264c65788f3130a2cfc4868a0915fa2d245808a9919b21d3419e895b12a6248c1f78cb5132e2fb44b48203188502360ad8b4480f32cd43318d091b9631c470440779dc2372c248402d805a2d1a03acb3b02e60f6202ccb4511a20d341c2405182d208540ff402d968200b44ca8b48805b00b45a28075089e016433084ff00a21ef403b8581005a2d1403a819709d6177c5a0899700f2196c6a6809d1326154a03cc07500b201e44c28b4080a32cec0b98563091a01441b7899c80a32cec18c856302e6065c27f84a111da028c05282050282014203ccc6b167d01de0168b4500ea065c37c4075805a2d1402c8b4100ea2cec3de8079011a18dc2c28581177a01dc3988bec80ef13fc227836b016a17d42c08e53167e0da43de88830cc21b542b385af00ee0e12046c0590cc22d040468985002e00540bc408d9682261404683bd0166161403a8b3b0f7a16045de8bed16810236059858100ea2cec2c287bd177a2d04046873117d9023602c8661070a2cfc74980f10166160470480751af611bc59d85f51a1203f44298e0f1a9e226476e86551d4e32dc6c885851bba198c0168f1116822c1c679876719b6368474d821d1f06023205ac4e509ad01de3de88830f620c4403b40b380f200b431b8b4480f301d459d87bd1bba35ec2378883005a2d1422780590cc2198c27f8f631d2603c478881af035a06a46fd88431c1234241888d9101fa214c7078d4f113201e41b58e53167e3b7421083690b3e195406984b10d8a023c7a7807709ca2b0c6a283d51f0617ec69d8fa50ce633cc0888767003e13bc6d08c7f1b963a6c1658eb10eee02ca03cce9301e206b470480751af611bc59d8dfb1a1203f44298e0f1a9e22646c887bd0352377401680590cc2198c7888b411d4e32dc03c858507aa34ec7c18fa519e61d9c6d08e9b14ba3abc4bb898b130a2cfc76e84210b3e3b8477685130132306a059c4711dc101de7298b3f084201741b586f7110637b44c785951c3a04442d183cf00ed02361ea8fa50b0a198459f8edd0842167c0478ee118363bb4289407983520164330807918de00540bc407980f201643308d3c80f306a402c802d168a113c3308b4100f226145a04079967e26545114075805a2d1427f844f0ac605cc246877b00b201e45a08a09005a220c02c81a9011a1ef403a8842811b00b45a284ff089e177402c82310ac605cc2d2829101a603741328cf480f302341188319168a158c0b98079153d02365ca80b3073101d6408880f168a113c27f85dd11ea309407f4059968201644ca8b4880b301c459d8059167e26145a04059805a01c45a080590e621ccc5f6405991062cd43348b4509fe01645a281b103520c8a02cc6370b022764118805880e32d0459a8a0d034a17d4032c439009501661888c26805b2d044ca8b49005a30140168059011a01940388b3b1c7a2d0403a873317d901d60468071167638f45a087bd06d626545a48075011a01c459d8e3d16821ef44ca8b491ca62cfc1b484210cc2113c1b58507035a06a4069859f011e1b1405a84e515862ef45f640b596762bac37b888303aa028453a8a570a8a290c3a840758dbe16142c08bbd17d901c65a089951692394c59f83690d4e034c2864065968226545a4802d180a01640168e5300ca2d0459a8a0d132a2d240d285f506f2012a032cb3b166a2d0403287310e662fb2032cb41132a2d242278e53167e0ad421086f7110619a41b5850700ca1b7c64685850bea276427288fb062237b42ca807480cb2d044ca8b49089e394c59f82b50ac605cc1b484210dee220c334808d06d6141c0d881a91bf6034c476859f0dd21b14732857f0afa13044ec853f1a8a0c4444f88b1161a))) (q (q (ReplayFast.packedGroup 6 0x265c02a8b35034a19a4295805f009617a44c98a1d168a01640ba838b195a1dfc162808080b32cec59a88a70c6619a43de81a31772190c57489b313522094150899b104623645424055968200b44c280511612011c6358b3e80a32bf45a4802d008e015402c8c051682014459a8a0d168e065c57e8b4916022fec0d1890d11e616e44fe8963116a018202ccb41008e2bf45a4805900aa01445a3802d130a2cfc06b8b47032e2d04504890d11e627f458084d080b3011c57e8b4916022bec0288055180a2d0459d8aeb0f7a011c5a38197005a068c504890d11e616e44a989fd00b201865a3892d124a13442248443056501665398a4f026501560238b47032e2bf45a48b010df22d12028cafd16922c040324047968201e45a38077005a220c37b8cff1682264c02c8b3b011a220c01686f719fe2d04023873117d9011e5a380511ca62cfc02c8b3b0d4e2de43cf8077110600b437b8cff168201544c98caf092a2a64446874d008e021438e859f070a01840388bec811b2cd433489971bee0f4a03cc995169101c602e87cf168219ac2838c4300f605d40d687d90a6204541cc4059968200b444186f719fe01546178bec80ab2d1c0288e53167e01dc01688830dee33fc5a08b45089e015402c8b3500e22fb4310873100f101565a0802d11061bdc67f80550e622fb203cc7c50a61015603b8b41005a2d1c0288b3b00e2220c54c86f70e9a011c04287bd0cd6399c4468cd900ba2d147298b3f0a0e01542bf857d0b021b542c983111c3a27d403c4055805a2d0444186f719fe2fb45a380511ca62cfc5a2844f16960ef42cf80550059021602e81b106ea386a03ccb45089e10841b58369070a023c33980eb0222046c08c847507920cec70b83aa80ab2d1c2278b3f099610841cb8ace80a301dc01688830dee33fc5a08997010a01dc5a0802d132e2c245a388830dee33fc54c8051132625a465789bb07262e4424f8c43167601e42c0853111061bdc0168077168224344cb8051132626ec4468cff195e2d1c54c8b0912d22e441c98c43093e2cec03c858111660bb450488f300aa009c0d1808d154224bc4ae408d91e62434504882111821744279895b065e254c2f2846b0ada293c530860f10e502165a487c90d5901e65a088f3132a261459f890d14120cf44ad89531246293c14982b280a32d040168985167e01dc5a388830dee33fc5a2844f00a201e44ca82b504c501e601688830dee2d0467f80790e622fb203cc051168a2d1c59a8cdd168200b44c28b3f0d4e0c6444186f715322824486844f09fe177447a805502e61dec03b888d0fb21b0c042888315321bdc3a6888d1412243402a8b45130a2cfc5a38cff03461ef44ca82b509061ec445480790bfa248c56987a5122636f2028c0771682265c59d87bd00a219a40464051805a2d0444186f719fe01443988bec811b229c4c98a0a80f3256c4ae84f30bee02ca02ac96718aa256a028cb41005a220c37b8cff17da0ef45a38b3b00e200b47c18077168226145848cf31b2226547d28d7b08de14b44298e0f0ed621bc3318d090ece0a1c2bd888315321bdc0ea846900f2160436a88a9111a068c3de84830862198459f84210622164c3a680470cd62d1422784ff1ec6167c0288b41005a261459f8b47167601c403b8b0919e636444ca8fa51af611bc29688531c1e1dac43786631a121d9c143857b11062a6437b81d508d201e42c086d5115222340d187bd090610c4330859f0b261d345048cff099e015427985d1011a2acc059408d968e2d142278f63167e24347c1892f013a257405a80d280ab2d044c28b3f168e06c42cf8b0911062cec3de866b168a113c046405180a202742d38385011a054402a85a30732025407540b591ea2402059c3370dc5027659f8edd1e22023c36286731e9e234c776850a811b011c441888d16761ef45a38b4509fe2d044c28b3f121a2824210892f12b6255c4da89b311ea239c19b86e31202290c5578385103214440478175101203ac06f85a280f32d0401689851dba35ec2378077161233cc29688531c1e2d1c59d80710cc634243b3828711062a6437b81d508d213a43a6888d1d4e1e143b5886f0af6225c32a89951f4a1ef46ee8f63168a2cfc4868a091f06068c7888637015619844978935035a210c2cf8483115206f42188f4f1dda04842858ee1094a01e4248407795fa2d245808bfb168202345068993013a01dc42e89bb037231d203bc09d005a220c37b8cff16822bf45808077168e394c59f80b3167602d44c98caf011a141c5a48bfb15321d3402380d10892117422180c715fa2c045a38e53167e2cec05a8a990dee12fc4418cd9067a075467f8b41132632bc5068b4906ea167c30f8bed0ad2009c1d8862903e623cc66040c781aa06c4624805b018e1aa4188807b17d903565a38afd1692110c54c86f7089212fc22e8b011106336419e81d519fe2d044c98caf1676283459f859f0c3e2fb42b48027076218a40f988f31981034644186f7168233fc06883bd17d902765a0802d11061bdc67f809d0e622fb204ecb4700ee394c59f8afd169202cc59d86a716f21e7c02e802d15321bdc441874d008e0274068cafd1602394c59f8b491696167c2a6853c816b2d245a38b45089e329c5a580d0816700b444186f719fe2d040598c2f17d902ce5a0808d114e) (ReplayFast.packedGroup 6 0x187460343879b9235ec2968dd1016615c464c8b371b92145464c838384fe07421a7c019069d09de14d827686f3317c75f4053879e010c02943759b92342407e8dd11bce2cd46788375193223740028bf11ac21dc21bbcceb16790d7e2c0835e86eb03f46e88cf11666379c64c88dd084e0ae21b9cb3d0b022bda1b0cd3d0e710d7e2218d28869b2d1c1b58eca868f10940a0433d9116319a19cccf107122cca149cdc919e215cc69a829316650b867538d4f196e0b846c98c99084e2d3219bcc1f0a12150a196c4911dc10cae5f5839282f70a7c0bd414b96ce052c6274293957e0624149432987d60fb40da432792262f04181cb0117010bb66b0851f081107a60f485a885932dd46c642c582d222fc3898f6285731da43b842b58d660ae2152cb43167e0d0427080c30886155409e891308461ca444485a685432d0c1a08b4909c2030c2218a2306e22fa4269429996ba3a7c5b8883710790a4e6e48ccd0efa19f2148c86d047507ce6d781f2850f284c3278b0284db2d1c26f8e7084cb0ec43d586f484c718744cf425794e629c412b84c68387070c29642578c4e10ea127c0af053e0742124c99f1bf108ce4c98b40843b228445c8b54843734d45788246839332245364029968207240148b3d168e06b42c0821d1676086c3198aeb046600a411c8b3c846726846518215043f1c245f6421d967a0914647421b80522cf45a38581035a18dc5a2415b9ec62d14776808f14da312c2cb8ee11de6056a10bc4ef1935085650a86670bd20db2108cb470b022d1c102c1ad0c6d080e770810a83f3151c2cf8bc081733bcc05c41ef92f607bc29041f39bb629740f7c78507bd056e0858b5d1e9e3564308815a81732d7405c41ed83ae1b4a0e4c029167a2d1c6388b34834f0d24535410b9dda2d047b18ef302a2312c66888bf0216069a0d7c9971c7506ae205841116a5068e1a4821b02f1056e45d81aa82173d8c5a28f7b1efa3dcc7ba80e91ece129c23240b99ea2056a014cb41130a00a203bc1450f2e3bcc0a88c4b19a222fc0d781331eea1464541811b1912068a014c029132a2d0202ccb7103a100a60148b43167e2d1c0e4805909c21aac03b8b490886151c1ee8341084219a44418b4103de2c042c08913132e264c0f886c50216101c4dd836f099e13141c280b90aa205b40f641ef96922cfc5a1844309c20d045d68d6483db0c44070407796822d24221888316761ef46fd88a70bea058c1b781ec80b32d040e48669168e2d2403b8b010b02265c4c9805880ef01dc5a3802916862cfc4898cb480ef2d1c03b8507168207245a480291686110c59f888316761ef46fd88a70bea2d2c341837303db244c4cb8993118618ea03bc1c9168200a45a18b3f1692151c5a38443121e01dc4898b490a7a3a1c2c0826280ef2d245a18b3f0a8e244c59d8b490bea2d044538dfb0f7a24345068b4308862c2c03b850109a1077e37f829883932cd45a4802916862d1c2218b3f039213841a08661175a167a0e4c02903c22d0a0e1cb11133d06f608d851882f3085c0018178834f04cc0d341b9823615920d7c1451de61e5c0a881ae80e303f45888070835f22ec6258d1a82b73d540ad419d914a29b43cb819c835704cc7bd81a78aca166408d415b9ea22d0c0ad8ac90b32046c2b2854f117e05a43088f6083472d742cc8f551591066e7aa815a82fb3a9c44b8dcd113105e677f8f010692105c207821082ef160c45e4169979e22f20adcbcf1ed9054677c8f0a828b3bdc456414390ce21c20a0c76b10dd002e005886e827f219c43741339f4a1c12090cfa50f11046e7d2863c82332bf45a4407b8f8a01ea050c759014104567268b488227140462b4111987a30c43b2410f922616d2085c6ef167d041e07e821e81ff32345a340f189262d0a075cacf167d037e0be85c681bb32ac59e40db82fe1d1a06cc9950f85035e046862481ab195c34740d183f22cca063c7b11679013e1ba804e818711345a140b5847a050a059c08d0799027e0d98de8813b264c5a04095801a069a047c67509d102362968766810b07444dc4081914e193435840798ca6166a03bca89013d01c621a8d4680cb195445540618c363b8202ac7a10f4e10c2028ca150be5012e50a895a808f16e41fc895c805b18c44dd40299682011c0148995180a2d22014cb4700c22cd43348051005a24342958b41132e264c4ca8b49141a012c02381a300ca23cc00480790052140427f8bb3195e25a446b89f9099a0fea014c02d168201440308b35008e264c4cb8669009626545a4807900ca243429585ff00520c4406180551682261402589951692244c1a98b3e80ab01dc1c58070805300b45a0805100c22cd40238993132e19a40258995169201e4032890d0a5617fc0408b41166a065c334890d0a5617fc4c28b3f122626545a48a0d034607b40b9844f0b96178407085b9116a17341368c110052092402a408180ee01c40ba805f010101e62c0830280ef2cd400488f3121a19a450681a300e217a4657896911ae2c4c56d89f880e32cd44868a0d125616e2032cb41130a2cfc489899516920d4c5a24061968201844c28b3e80c3011c5a0802d00a22c2463540599376243c2164055921a04f4489884f06ee17041368547070a036c06c849900fe126a025cb3b0f7a2d0424e8051008e00b45848a09121a)) (q (ReplayFast.packedGroup 6 0xcf60308b35167a229c1fd8b330c9e0f5c5a283d9168e113c59c80ab0c6e06c40d9833d14450fee5998061166a193c1eb8b4507b22d1c2c08585167a229c4898e69166a2cf45098b41034a17a46c683530ad2027460a86d104522fb21fcc9c518710f5e59f898516810d9e346867d1d3a11b21b1c36706c60f5a09bc41f05ee04da0e1c77303862ce2125cb391c62092a1facf7d1c3d04867bd812087df3dec70f43bb9d3a257a099cf83026505166ed81448713228c0a243878caa05121c1cddb11490236046882a86eb34dc41542878ff2262a13ccd431dc5095e12b8b34849f08ac1c1410b82160e1a123c24f167509061438b34840701c412041f987122d120f9c2471671037e0c080de83df005c32f410b80e220fa059c0711b22164441f80b31671041e2bd817c81eb353c264817c81732c144f1875f14f502ce6b68b11016501861ea8b47168a0f640308b3904f22cec66e831916762ce45a2844f064608c40d480f480c3018459c8b47168a13fc1ec844f03de134413c80ab03620da408a4061967207bc13c80c3168e2ce45a284ff07b2113c0f784d1032e35ec6c88279021606b459e8dfb1a12041c05581b10b3e382403083531b4101867538b4716722d1427f83d9089e07bc26881ad1c1233c43b98d910386214c0cb8d7b04f2042c59e8dfb1a12041c4158d4f166606cc6cf8e93015606c45a081410af605f47888f8303e631bc76e82cb077601847a7869f047e07e2030c2cb017205ac03041ef82162d1c1ec8b330b0a160428e8b3d18262d04395862d0e622fb2085ccf10ee62ce46c881c310a62d145a384ff07b209e42278f831666372403b8e7f02162d1c1ec8581167a16145998b070e661cc45f68b40821713440558197035a06c40d98d7b167a3824511811511fe0c8c445865b0992353c5a08c67047e0da41b7855f0ab63774453869f1d4e05f426d8d0906ea3d3c273812503e636bc24881ef07762614788820280c33a6c75780b90f2e2dc4030810a87c702741c943e187da330a1e1c65917b10a4e684819d8f161642092cddd1af633c414981250541041e6788107166502e677682cb11563d8c05c83c3033902e67768cb71b2629b46258597017109e65a08985167d01e6662807881e333c46bd85731bbe372407841ab83560ff20e7c1cf039a09e21efcdc9167233c43b98d91038637446838339070d0f7661c89c713490f665a08995169101c60388b3883e73a9c0f943d7960a281c3ed438995d60e2215ccb011611086e15c800504350aa61548c9884f713bc55c878a820f15cc083415b8c4e09ea05cce9b1d5e350c770815b01710f466788b33166a341c59587708767364459c8b33166a2cac1d9438797362adc1c343cf8d6a2e121e6c03513f90166536805909f5063e0b3818e878700641f988d2873f18542d443078c9e2b8c6da42b5873e2cd2117c22f166509ee30c86b31475014602e88e480972d144798b431666221459a8a1507862ce41838035009617cc028891908922a9a117c6190569081e117868484071e5c76e820283970fcc3d0405191e62ccc4428b35039628541e180510b72140448c827b040e0ec21e4c53f0ab633d21e1cb3312c216dc3968db884f706245a18b33166a33843268a29113e22c44fb891d13e2246c13d43bf8a7e157417c41519ad205421ddceed0289063e0a6818e84030a0413e820083270b8c0c981c6874f18fc650438b906a2aa21c4cb4514ee33da1c1c2e3004a1e8a1a3cb35141a289a193c99516810a9659b8382836b116c22e81b4854337246bd8ddd0ee22cec6968c72836b06d40aacb3d019a180a0a5c2fd1116311203bcb4116660e9c5a48077167208e459e888b047e08f45a18a090cb62d1c34f8985060616141528d0f122e1cc45f6407796860e9c03b814b1676244c6de414b9682052c1d38b4916722ccc0aa85850c9e28544c28b3f17022d245a383bf054a1f0448a82aa82ab0e9c59c898501862cfa0a5cb4116662ce41d38077166a28245a48b43087a15245a3814b09c213fc1dd865b167e0c9c06183bf0b0a2c1c1528919173d03c666683a1000a0ae203bce6316862cfc1a08edd05422cec3708cf10ee6372421287951bbe3c447b08b45074e2d242a48b391ea20d1c5998b471f06030c1df84e1088603c463b85850afa15fc59e8e0919962d047768d7b0cb6353c35d82a50a5a15ec74989191ba222646f3865519323a6c16580771dc236442b983890eee301c4898da31b4a30dc17c81f10432055460642a1874e2ce459982a107860eec59f864f01860efc580823307150f0e1508b450eea2cf41d38b39167e0efe5a48b470b02030e5a1834116922d1c76584e108860dc41b780c302290a861dd8b3316720e9c59a814b168e2d2459f82a11602160458387330e622fb45a043bb930a2d020a5cb49168e2cf41b9858101922d040a583b9930a2cfa1d9ccf11a0e0ce412343899b92350c5c5840500360e22182c30516790ebe59e80cd15ed0eae2c584f4874f26545a043a19b922cec6ef86e107410e8e67883a282972cf40d68b4315ee032c222814a87470e1c5928dc919e235ec2968dd10a2a0e8c0c681d0857335ec6788b3307e20ae21d1cdc919e235ec2968dd116660e1c21b85148743086c666439f8d6a22da037cb3b00de0e62026c5e700990e2e3e082aa8713) (q (ReplayFast.packedGroup 6 0xd7c7a7848b01ee08e459983071052364424686f7067a1c4c44a8d7b1682049c59a8d0716562834070849703aa1ecc19a84011d2621ac59d8ddf1dba035a070ccf11af636442b98b39166622542468b4706d60de41fa8829035a141c26a8a1f08b6049c59a8b2b1a0e108c5a08a0d040a3d841af8f4f091603dc11c8307067a1c4c23f852d0f261dcc0ad8b4707ea2d0411c80e10ad20362070cb47091a2ce4599889506d60de41fa8829035a141c26a8a1f08b6049c59a8239060e03844eb8a0e81c32d1c2468b39061635ec6c88b33112a0dac1bc83f5105206b428384d5143e116c0938b351656341c102835f1e9e122c07b8239060e1bdc19e871308fe2d0448485c512620acc76e8ad715a61fc407083b1134a06542e78e9305d22cd45a08b3310d6218457d898f006a384c51842e981ae07e46ef419596661d2c2d4860b0f522f941ad8b0482b72cec6ee879108d606547058c1f0be2326443c82e9068e283c117850f02b60d744f78e931dba273c0f98f111bb212121e7c985167d0ba65998b411676265c19e8aeb0c660de45a381ad060e242449882b30fc21fc43f580f30f7e31941d882d911aa0e4c4eb82e881af33c42b984230dc2035c60f8579059623bc3b9852d10a605042bd8899168e08147b08e0b09f63c441e740e196820cf400288eb061e11f466080e1014e18cc5b14127968e2ce40d683f504720de41b5817100ba03341d7812702ea21ac1348b1b08aa2f74741859f11fe0f8462e85690b750ca65a3844302c60ca422f448d958e0fd2245c3f506f22d1c5a08b4308860b3223fc3791682112416643f588822d02121cb411666062c12140e996863d3c074847e858b3d3c5a18ea709d229b46258abb1a623bcc5ae819b058a04cc1fa840e890b0eec6c98a8f082212061c481510901120e0478cd71b250bfe2ba82fe88f315fc2818e4488eb24344f08a0082ef0b2c55d8a6d1a62312c779817685532d1c26884d506e21c72148c4f71bbe2cec7498291147203d4154847482ef2d740bb447580ca29b424042ff917636c423c416b9d260bfc0a88ef31896165c45d813302d6103a0bbc5971ab205dc23a44818f2e312c23fc8bb08f3334423ac13307de046c207c56506f214620deca6d189633440de88bf1de604cc698851900320fcc08d88d307dd06e66c98d31071205440dc41bd881e33447b982c50379117e6e18b48877f0efc5a4416382c62d1a0e5ca6d03960b4221ec5c9148900a60148b3887fb35cc1ee42999caa369c1ee416b82360fbc6ac8b5d02d60a621fac11b07de0fd43898f6315550c9e7768326848b2d241228ca687f32d242a6823917810f765a38b451ec21c4c1fe40df81be2fb2193c89908790ab669882ad082100a601483271691098e2f58b468117341c6bd8d9b07e2022a0f9c3f907b9022e6838b351a6a022c0f942499af611bc53682d11dfe3c045b88abb13a60744124424f9af611bc2748d931932101400d82631471067e1158b41168e067c127845e863f0b8c0cf848b063d11c64ca8b4088db0e7c378446b96822ccc01a8478887b3954165843c879f104454783ce873f172451b42c19682282419e88f3190a36a416041ed966622545a08a09067a23cc2e481d503da1d2c398895b03b20e7c6624469912e2264202801b0c3a01a2232cea7065a34cc1e7c15107120ff20e0cb4114120cf44798b330582070430a8cc4866b2cd462a83ce86630cd4243833082c7110c0b1445f967a0b8c0cf8c44833b33c45998c99079631840ce4161966605841a28be08577101400d838f0bf109ee6848d9119e235ec2b9827b16710aa66a782a8824b2cec09282bb1999113664c8aff07a90d165a384eb032e0d12225c44914562892222c30b063e18fc587443d94da0ff221dccd107dd0aa627482a905c1068659985c9034110e64ff843e83731e5c62581b8801710d4005443789ee002a21ac1c310d901863318060837333440b481b8885f1a742338c4683431ad42d44081968218cc50a808103410f5633c83cb974a26f446e438f880a00645f842799dda09e2168ca6d02a21e3c1ea427984f20544779842e849b12bc1e54243830a0e3a0f4ce7d1d2a0a5a0ebcddf04862cea0e0c1c112aa075c0f440c9967a093406482d08863112c2f3859f11bd10b66788d9103862ccc0598c4d0cf1086e6c88cf11af615cc10d8b38823b3a9c67887730a5a214c0be88971a9e047404642879d4e34cc14344238ee601c44298375162202320e9cb430dee2ccc44a833d0faa074c48485c9087d105e1c38e5505963bfc7808b71090a02ba208ca8f05fd09ee6ef8b3b19e2070c59980af04f6090a205cb330c9e30821ecccf1065a1684698432d9d4e0cb214ccea705310cf65a283d9067a2cec5a3840b12260d4a207ccd1117e04cc28c811b07de0fd47ba80e910a22aaa156c40500360ab2205cb3f130a2d020dec3ef024206f20dcc3ef024206e2203c1b111d9100659988951a250a1e1bd8dcd050d0f5676e8d30867b0f5419e419580e206521fecc4b0b2e22ec09983d70b0d0e26776838887f71dcc0388853011a353c1658a6d02a23bfc7808b711a62274c0e88c73151d02163b9807110a6050404688771a9e226472a83871dfe3c045b882cb13a602121ebccd107de046a19ec3d9168a2d1c22783fb067a2ce427f81ad09a1) (ReplayFast.packedGroup 6 0x269446a807883ab2ce40adc3f5168e10cc1b588291696167c0ad407f96760cf41fa8b4708862d0c389844f1ec23d3c2248433168213b425e8931056615641a1807f1c12071c30f82df04d21c9420d80a080ff2ccc59a8b2b1af633c43b9852d10a6341c046814104b615ec44c8ddf16763b741fa8793168e075c24284fb1b4636940e8821900fe187c0d7c41b0e49056e5a38d871666221404283f506d60cf41a685070f321cdc5a18e070f8e114459081d512d207f2070cb41166a283459986b70cb60cf453b8a7512121abc39685c9116210e2042c08507ea301459c40859682080c0708b3d15fa0de41fa8b4706d62d0419e8b3308662ce41a688290a0e2d0c04284ed02b601740ec81af01c22cf45a081dd0e621ccc5f641dd96722d1c04284ed06f20fd41a68b430866038459e8b41067a2ccc59081dd041638f45f6420b81c22cf41bc83f516720d345a181d916662bf40938f6119e21dcc6bd852d10a605047048c3b1d2618340c28b4103161e8430c818d02b60cf43898e531dba3d3c11d8d4f11323bb47888e550f2e22ec099840f02360fbc6688c4b14da0b2c13d89d7081506be59d8aeb0c5630bc3de88271466239442e84bd036206bc00081148407261459f41f3831a062c5a08b330e5a365a0eecb41067a28bc5f641d982b62d1c04284ed06f20fd459c834d1686141c1b5843301c22cf457d8bfb166622545a0833d03b2056c5a3808509da2ce41fa84331666225418c81dd03aa0e7c0d9858c83bb0fd41bc80e1167a2bf459c812702b602147298edd069a3d3c5a18cf11af636442b98afb15f23c440ee87310e6607ca0eec33d12123d845a384ed0e260fd42198e09167a2ccc44a8b411b3e263c5908e9300aa077409c41d996762bac4cb820b0b92075421e839f149606cc70281d90f5a07fc4788203087d082e59e8b3b0f7a2d044cb833d15d62d1c2768b4306f22424105885d013e26ec416826b0565082e19e8b43167a30bc5998b41168e13b41fa843316422fb2101c9ff08f907ce5f68b40827333c43b98d7b0a5a214c0a0860d168e3bb411884e709da2ccc11d8d4f113239543cb88bb0266103c08d83ef19a2312c53682cb015e368c0e8813910661c94332842881bf037c5a041dd95d6265c61787bd035e25a406388f110161fd20adcb3901c22cf45fd8afd06f20fd45a08b33166a28340ca8b3b024e056c01a824282b733c46bd8d910ae62ce45998b351656341c21187730a5a214c0a080e11c12353c2bd8b41141a2d1c04284ed067a0de41fa834d16861c4c59e8e531dba3d3c283843315f62be45fd8afd112a1e4c0938f61006a11ac6ef815b03ae242443c81dd10ba1cc404f8a3101be24c435c8e9315a630e427d8f11090907765a380e1167a2bf4599889517f60fd4219808509da2ce41bc8127006a056c7768cf11af636442b98b351656341c21187730a5a214c0a08e091a9e15ec5a08a0d08d6075c43c833d069a2d0c7b087131ca63b747a78afb15f2367c4c78e9300aa0b2c20b8a6d0aea22ec099840f02360fbc6688f11189506565a08b35141a2d1c2358dfb0c6d056e5a08b33030e06240ea885d0d5d049e5a3863706d2101c653408581c22cf459c8b3306f20fd45a3836b14c600d457d8af917f62bf47048b41010a056c59983f5168e2ce4283836b09aa1e6422d80d3076e11245318035067a065459c805d16820fd42a68e53168e0dac414850709aa06c42cf879908b6034c0488bcb13a62ccc30c818d031610cc1a68b43151623fc2b48265076e11246cf8895067a0c64093862b1c7a1ef41458827041619246608b2d15a61b3c478870b0655049e5a3836b1672141c26a879908b6034c0528319078206c469e8e9314c63d8467887731af614b44298b3304760a746a7859d024e0e943598aee824f33c46bd8d910ae62d045a38b3903621534729836b1052167c069809117963bb476e852d0ee6214c0a0860d1132105c6ef86e11e220cf41a68b430e263d3c3c98b331a1209ec09384851e020bb466689d103e61de20cacb3b1c7a0a120adcb35141a090a042c0e1167a2fec57c8afb07ea2d1c219837916720d345a1850706d62a2c57e84d5036223fc2b4854d1ca620a42cf879908b6034c0488bcb04ca3bb45998d9f1d26298c7b0833d0e263b747a78cf11af636442b98e090f2602145a38b3906d6141c26a83f5167a1e6422d80d3076e2ccc2248a63006a0cf41018b4706d62ce428384d507ea1e6422d80d3014a0c644148f1100ba06c447f8e530b3e3bb469e8449069a2d0c5998a8b1b3e298c76e8f4f19e235ec6c88573086638243b9852d10a622540ca823b1a9e3a4c67887731af614b442981410c1a22645a3836b0a0e135420b829d0f2e270c625815b14da0b2c05782471b46077414b4203967638f41424085966a341c5958dfb0406075c59d8ddf1e220b2c67887731af614b442981410c1a22645a080850f2e12144e184fb18963694174c05514d90a1659983e3030201e2132cb33112a2d0419e85c903aa1d3c54881d90f5a27242d4843f0fe21fa44f189ff07ee1c320cac569167a2ccc44a8b41168e0cf43de828b018e2cb44058c4104c9056e5a3836b16822dc402a859d096e1d52093cb471dda034c72983ed1dba3c44165828481c32d041e78b4707ea0de41b58b39143e116c0d6850709aa))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc142408596820cf459e8b43132a01346788d7b0a5a382459c8d910ae63b7400d8f4f0e26037c7498231168e329c7b08ea70ee6214c0a0860d058e11a46a78cb7016201347538b3d1686037c7498e0919e21dcc6bd852d058e353c65b8853028218346c8857308d22d1c2248b41067a26541188ca71ec2153459c801b06321c4c7a78edd11e6187c2b4868508fa2a740428b7d068607a40e884b3015e3c4404f40d78a6a19141f683eb01a613442808206800f0cf40268b4100122ccc44a8a7714e229d453989090b9206840f686390fd22a5c4f189ff0e1a001a058cea70a523c4441981d1096602bc04fcabb0271021619e8b41167a0024599889515ae2b4c3f887e10fd62c142d985a913c62d5444f80070e7a031a00dcb39167a006c5a3844307ca2d04504833d11e62ccc0ca8ecb167626541b88d651d9a02ac1e6401b99e21dcc6bd852d10a605046838b33166a2cac046804d1c12353c0838b3d1672056c76e8d911d4e2d045a3833d16863d3c389899501be06547498b3b1bbe075c47782cb15760e241188ca71dda3d8400d81511de601fc17f8b7103a213f200dc04d1d4e2aec6bd8d31055a101400d861d1a4501fe2ba8b4105fe22ec5b881330966103c13c83d680eb2cf42c081b4809b0fd459c8c05168e013459e8b39035a0fd411c858116660c1c03a8985168101d65a38b390a0e0fd40268b3d0b0206b41b5807506262bdc06480cb0e3a288203acedd167e2d1c59c850707ea013459e8581035a0d7c5a18b6b0dee2ccc44a8d7b067a1c4c7a78d9106d62d0459a8d071656283403a83c10c320d1c11786b3141e090c1888e9315de213c4f789e300be16540588613026a1a842ce809f16de0d0c5e282b306a229c410e8b3b1bbe035a03acb41166a28345998b2b1a0e3b745a38b390a0e0fd40268b3d0b0206b41af8b4316d61bdc44a8d7b067a1c4c7a78d9106d6287c26a844900ea1fc44ca89310642074c48489a513da0cd47498b3b1bbe035a03acb3907ea2d1c0268b3d0b020dac50f844916822cd45068507035a0d7c5a18b6b1666225419e81a112120acc03a8b471672141c1fa804d167a16040d6835f16862dac1b58a1f08920acc1a184d5167e153411c830516822c9c134891301b206bc1ff4075809a2cf45a3836b167206b41fa85810a0e13541af833d143e11245a1890912621f845a08b3b15d618cc07983b111d60c3c3ee404d809a2d044c28b3e809b01fc0428b41168e0cf45998b390a0e056c02e817100fe2ce40ad8b470a0e2ccc442865b07ea01342c0808502fe0da40b98b7906322bb43dc87bd00e905fe0428b4707ea01345a08b330cb6265c2c08051167200d4050417196762bac3de88270c5634ec472415b831a06140c58b330cb62d041a38067024d01460bf818307a501360288b41004a01fc0c683c1030a062c599865b07ea2d1c1b5833d1672141c7298829143e08140d6845b006a1354136812702e2118c0ba815b168e139c0d683f50a9a328416f826907c20c74741804d0355056e59d8aeb0ec1049e5a08b33166a2834104405180fe2ccc32d808507ea2d045a3833d1672141c0288b4107ea2ce44ca8b33024e00d40ad81c70e6627541e141c79666196c5a0899716720fd44ca8127006a02141e981830141014659d8aeb0f7a209c0ca862b1a7601420adcb4100fe2ccc32d89970c320214068813d122a0f4a09ccd931a62120203fc07f07ea301459c40a1966604e45a0407f967201fc5a087310e662fb203fc07f010a0fd45a3858116661cac3e387c5110a196c4ec80670142060403c40a197da2d0203fcb41014201fc4c28b408143261459f407f80fe0fd45a384331666196c1b58b4116720d34414850702b62d0c22d80a1168e0fd4227844916720174599865b110a02145a0833d15d61ef469d80f7038e0c4c1618613188211b20e3cb3316722d1c0428d3b1682265c19e8aeb07ea113c224805d0a0e35341558aed062238bc4788613188211f41cf890681432cec18e80df1d26075405083ed179214a42978025035a071c2318e83009a0aa4419826d05be09a417381aa83ab2d1c1fa8b330cb62ce40ad845b0a0e0dac414807f168202840128cc3035a071c2a68e83055209a41ca839b07fd06ae1ca839b03560e6206fcb331b3e1cc406f40a187ea2d1c1b58b391666196c0ad844f006a2d042838885010a075459c807f06320fd41a68b431666196c0ad805d168e141c2198885010a2d0419e84ed097a184c254839f121202845758997055623c423e40a19666196c59c815b08920fd45a3807f0632017425e8507095205d4375844f168238247888f61132a02843998bec83ab2a2c3f187c50f8e04e64c9807881432ce41fa831d168e137c2738b41063201743098179067a0d345a187131e9e33c46bd8d910ae63b74219813880ff2d044c28b330cb6075448983f5168e110c5a1844f16662ce401a80e10cb606542838d9116822654788808506d6076404d81dd07ea2d1c2218449086613b403f80a1073a3a4a0eec4d50fbe24120ecc3f5168e110c5a1844f16662ce401a80e1166a2cac6bd8cf10ee614b44298d07011a050432d819504b615ec6ef8b3b0a0e36445a0833d132a1c4c7b08f4f08923c4476e808506d61e4c2f68e93113201fc26a81ad120a38243e287c703ae12143f084fb16fa) (ReplayFast.packedGroup 6 0x33c46c8800b0ee6070c163804d1c12353c083833d16722cf45998ca7006a3d84776807f16861c4c0038ab7141223cc7538b3502b60ce435b8009015e13a41c38079137603843e28051004e200457c804b1aa62a744d68f111d2605da04fc33d166630bc03c409d867a01fc5a187131e9e2d1c00384eb108e3d8445d8133081e046c1f78cd11e22312a003c00716720166599865b0c9e2cd43288b41168e0dcc4ca8b48800f001c02c8b41168e16042204059968201644ca8b48811b2d044ca8b4880b32d1c0038b4100b2110c16640599682261402c406996c21a145ef40599686001c2a6823900d22ce402c809f00b2001c59c8b47040a2d0c11c806919e235ec6c881ad0a5a299450c826704d207bc0468541013902365a381ad0472299450c826703de3c44599818b031a1da45a081850f42081476e8f4f1686382c678877310a605040268ea7058e353c7768ec3020e395404683dd1a0e29b40eb808e813f2d0459d862b067a2bac47980a3198209a448989d3179501660038b39168601a404f800716722d1c1028b43047201a40d68d9114ca2864133826903de0164238809c80b33c4476e8b41132a2d1c50c826703de08e453282051c1606b40468eed19e21dcc6bd852d10a60504163804d1a9e041c6ef8f61067a2d0c3898f4f1d4e2d1c5998b351a0e2cac0eb84e91b5e0e1c232805907b9027e5998b411676265c5a38205009a282405d845b08ba027c05840bb859a2d02058c33d12122d045758a09168e112422d845d03f21a6c1d783b10e122cd46628bed0c6617a418085b881472d0459d8997067a2bac5a381ad1412311416c8b350622085431982331aee1d0c5f6409f875e0ad204ec33d16822bac2a68a0911e62d1c599808d166a0ad43198cc11226112c5e581f91ae902360aa80cb08b637ba034cb47000e2d040348581088101a60bf8b47000e2ce40d6804d1682282419e88f3166601a422184e107ca13644a98205006901a60038b39013e2ce40038b4716860814058800716822d1c59c8b43040a01a45998007168e0cf40268205006a10cc0d688951682282447985c903da1394046891902261a5c0e081eb0e621d3a046cb330b9206240c38b47035a2d0419e88f30b7227f40f582a90e9e0f8442f8ce080d303cc4c2804d1d4e33c46bd852d1686037c7498773058e36442b98853028221dc2348edd000e2d0419e89951dda08e40128b47167206b45048b33040a00d41b682dd04be09a417382df1e9e2424046891904da3c4404e855d0ac20f6c5a9842f1caa0f745368d93196e096c03481d1023e028c05d40b181e62cea04fcb41132e2ccc5a38b43040a00d404f898516820cf45a1854d132e061411c8025168e06b45048b33040a00d41b682dd04be09a447980b1122a245c04e8cc5195e25a42b4898302ea244c14b8bcb014e274c66040b196820cf45a18b33168e01341028035141223cc4a980d5011a25a452786eb17d9027e19e80d71665027648b8915195e2d0419e829502ea30744cb8392811b2d1c11c8b41004a06b45048b33067a2d0c102803506da0b744ca854d04be09a447989fd01aa134448982f9179615a423e8297014e265c04e8cc1137632bc1c980270dfd01fe5a38443168228241f28134800f001c1bc8b391682006c48a8917132e0f4a00dc379167a2d0459989970036264c4dd806701b9006e1bc8b3d16822ccc4cb80d504c1001e5a0817f130a2ce459e800702e2030c5a08a09168e110c1f28171026a2cec19e8c2f01e62d045048b4708860f940b8813516761ef459989970c6e24dc033899300f1001e5a18183167a2d0c06f8e9316820cf44ca87131e9e006c76e8b391c1233c43b98d7b0a5a214c0268ea7168e2ccc0038d090462329c7768f61006a01fc0c58185078206344cb87a10ed202346a78cb701ae027a03fcb41132a08c42a681a116722cf45998b4716820cf45a189950462329c01a800701be3a4c7a7801b1c12013403f8997185e0a1203fcb470462329c7b08eed1af633c43b9852d10a605043068d09023a0cf43898edd1b2215cc59c8ea716822ccc6ef82c704f6353c6d7808f1576105c058861f0ad206ac53b8a751aa61da40e589a51a6213ec7798d1700fd06ae5a38231194e3d8459c831916820cf4479847b08fa021405282971e220a7c25981b88343244c29a418396762cf45a0833d132a2ce45a3818316662d044cb833d167a30bc59c8b47089e00d44c98078830703cc31b80ab0362167c47f8331022905fe5a08995169105ce5a38b3300ce0c2401a4171932a2d0209acb471d960dbc1b888ed08862d0419e88f31666359465383cd1d9903ce5998b41132e0cf46178035132601e206bcc2f013a01e204fcd7b19e21dcc296885302823a4c3068d09023a39546c885731d4e377c13d81e7157629b417f8ef307b2085c698408588b62ce438e80d314a9001e7048cf10ee635ec296885302822cf45a180df1d2618345a0833d132a1c4c7a78edd1b2215cc59c8b33009a28247538b470462329c7768f61006a001c0c5818503e61e844538ddf058e11a46a78417196e079c5368575117604cc207811b07de33447888c4a800f2ce459e8b33168e2d0419e8b43132a08c465380350a9a10cc02688f3000e035c59e8b4708662d0c59c8b3316820cf44ca8231194e00d40038085132e)) (q (ReplayFast.packedGroup 6 0x1eac07b88f301ca1c7474183b501db2fb422a89a281cb2cfc2a680911312077c5e540e196820cf46d282211b45037e4c28b40818b031401840d7967e01fc11c8ab709de0b94594871f1a3205644df8b6d02ca057418a85570ad502ee17282dd01762b8a067c011002a0de46168b490e3a1f4c59c40cb883a04a409680e28187003400a8dc080eb2d14188830b1676095c31a403b876a265462d403196822d1c2c082cd00760cf403a8b41168e160459c803108b6117438e83af076a30bc5f640af8a02134203ac03b19e21dcc0038dc9084a05045a38b39035a08e45a08b33006216047538b3b1bbe1e540cf86e100fa35ec17e852d1472307c08380c3122626144cb8993059a01442d88b3f1dba116c22e80750e3a3d3c06685a713760ed41368bed015e1bb465b88c51d25030e4ca8b4081832cfc04b8419080500ee01d8b3f130a2d0201dc0c1168e00ec38e8581059a2d02060c029013200c406082e5149a108407785a306762d044c2891301d502ee336866905ad028617283a7170500c60158995168100ae0158c6f167d00ae59c8b470b0208140158ddd0062382c6c8807f0a9a08e46e48b47035a16045a28913144a190462d844b08b611747a782d3011e0ecc1b88b4100fe37246838e31084a092c73f8d4f1d4e0ce459a8b33165633c40858daf1676284c5a287131ec203d478888f315d6261476e84e908ca33341508df5068a1c8c0b0402b968e16045a080a100fe37246838e31084a36441258e7f0062382c6a78239168e16045c18339166a2ccc5958cf102162d040d68677164e03d4182800f00561a7c1368f4f122600d2050c71d059900d67538daf0b0209142a68eed05ce08e47888539077e15841ed842f07060f7453684e9130a3b72018cd9100fe37246838e31084a092c73f81410a9a08e45a381ad166a284c2c08ea70cd218fc018891307f228943208c5b168a11247a780bb194211141728b4116660ce4216807711e62cac1b88107014209b401a80c316720cf40348b470dba2ccc44580671532173c4f68113057e07d435140c39dba3a4c65b80ae81772d1c2c0854d0472316c1da83f9168a21a459a8a1d168100c64898b47035a00c448c858104da2cd4509863f0cd201fc2a682390a72316c0728b2b014202641728b6d08420bec463803b04ea26fc18a805f01de05940988b3a814306b42c08919121a058c7a7826d0dba2d147498915122e2cd431f807f1b92341c71884251b22092c73f81411d4e33c45a08339006a02cc76e8077020e32dc0578a47014102be11c85810a9a14e47888ca1077e15840574031966a18fc6c8807f1b92341c7188425049639fc0a0854d04722d1c0d685811d4e3c4406789131dba0fe429c8a250c82316c5a2856908923d3c1da80bb168a2cd4509866913be213c48980cf0c7e01fc2a68239168e06b42c08b2901320b9407581571d4a26fc47c834300622cec1f48be10fae140427682a881772ccc6788b41067218245958371132e264c74980b304da028403b8ca1077e15840838cb7015f0b9c16f842f1dda0f6c14c407d835a01f45934031880600c46198b5081470b2c6c9838f1ac5028659d8aeb0baa305204ec2a307162cea047cb47035a08e41838b32811b39fc07a407f8052001a03dcae5168101e60728031046a03b41cc40779b92307c152833680e30dac2744069800e01da033cb3f1d420e741754059967e26145a04051968e110c562404d800e2cec118807716820cf448483b10db601a2025cb41067a23cc0038077193a0d141608476806b26145a040278cb62cca00dccf10ee6001c6e484250f2a04fc6a7857b16761b846ef8d0716662cd459580711472326443c8eed1af60f4466683bb09060e1c19e80770e262d043cb89c318960544536832d1dfe3c045b8879313a607441b38138800f2d040038985167d001e00380591671001e5a08441004e2d1c5ea800708ae001c5a38b39032e009c2c08b3d17aa0de4275804d1682282419e88f3166600d459d8aeb0f7a147474788a900ce153400d899d08b224642d38913027a0cbc04889ef13c627fc5d386c70e4d006e0268b3316820de45a38581167a147403389970096044c48c801a80972d0419e88f30446352201acb41132e001c5a3802717aa2ce40178027168e1604599837916722cf401a8051014100be0318b47133a0dc41914027811a009c4ca8b40804f2ce40038b4114122d1c19e802705c608e403c837708c22c9c188836d166a2cec31985e915d62c543848bec804f001c5a38b39032e13ac0268b3d004e2cec3de804b005e2d0c5a08993004e2cec4cb8b3d013d01e611c800716822d1c0128193036e2cec1898194809705cc59e402f9682282419e88f3168e110c1f2802e804f2ccc59e8b4716722d0403f8b430462329c01a8027132e264c04f402796722cf45998b470462329c01a807f168601345a08a09067a23cc4c9899701b215a4013850113fa357c6a48be313ba32bc114872a804f001c59c891300963c4418c8b41130a3b744cb899319e23644005877303860b1c0268e091a9e041c19e8b3d16662d1c1188ca7006a3bb403f8f4f1686065c55b84eb1d4e0aa43b689031b0a0d2472a8797013a29b404780af00f226ec3e2807b004e040c149404b8a9a244c29e8449168e2d0411880d90ad2261476e89971326) (q (ReplayFast.packedGroup 6 0x51e51c81aa824335ec2968573024100fe59f81470b3e00fc1c241b59cf609ba0d7c2db167902de59f80990a9a06fc05b41ab9932358c704800b1a69068659a8d090cc60c920cfc985168106162c88184832b2fb45a040bd883632541d4408789fe12242af820c807f08fc04380bd01221534037803e831b3b7409c418b917610ec09441219472113200dc23d01c9005e00880170035030e00980c3167900a601480068237048408d41298252046a0aac249168101e60aa80788097012c59c40f1800e03c2065c0cb166506267408b3e830b01fc1d040a184560282085c10b167104662ef811883070c6c23c417f80ea0fe20bbc2d1168105ce00383a282e301d466f416b846201d429d416582aa31a20b1c155187d058611c807518b101de03f807682bb0554594411b8236103a0adcd9100fe373a0accd9100fe372427b41558052001a0a5c33d0e2601a208dc075023503a603a80e880a301d4028414180ea06f209fc075058904ee03a8176827301d409c413580ea0a42099c075090904c603a816a825b01d41df412980ea04ca090c0750241045603a8114824f01d417c411f80ea2f02081c075136103e603a825281eb01d46b240f380ea14f2075c0751445039603a8c5a81c301d447f40df80ea190206bc0750c3d033603a8534819301d429b40b18ee61e54212807f1b9101d64ca8b4080df037c201405f96722de43308aa480b700a4003405991162702026c40500322a1a01ac993168100ae172888e80172d040058b4680372cfc2cf8c8080172ce40668c2d169208e400580cd06f2261406b82cc80172d044ca801b168e03ac59c81ad19e236446bd85730f66001c6e48435038639fc03484a50a3613bc5a0834900160cf459980cd06f22d2411c84dd1e223d3c18386371ec200ac59a8d07085a01dc2bd803515f20d641ab8e0b074601344848de512fe3a4c76e8326809b03ac0158d07000e33c46c88d7b0ae62d24066803515f2382c1d1835706b20d546e48435038639fc005842d00ee15ec59a8b47167206b41bc86371ec2006c26e8f4f1e2201a407b833d168203e455c84a50a3613bc1a48da50faa1f2c39f863911b6191c76e8e93064d00d65a080c9168e006c1b58b49167203341bc8239166606b4183802b006a2d0459a88290a0e28846d18da50f5e1ed455c87b300d20cf4277851b009a2d242a68b41166a28345a38b3306f2017c0f281e300b6049c38e859f11fe0014048806f0ad21afc319835d174e3302026c04d12120d1c314835d0c1e02c4660404d968e2d2459c80cd06f208e459981ad060e00ac01a8b41166a283431b806901f22ae43d9851b00b20634116804d00b22d1c00d836b16922ce4066837904722ccc0d68307005600d45a08b35141a141c5108da31b4a1ed419e8951128a0db4443847d01c22b6c4f189c506c5013631a8075009903264c28b3e816315a406c405980562d1c59c81ad169203341bc863704722ccc183801b0a0e2d0403480f915721ecc4d28127068e38bc4a88b60806b2d04479833c8057006c59c8b471ca62ccc0348b4101e60cf200dcb4116722ae403480071666006c188830b06262cec1208985000a2cfc3508995169200ac01a82390a9a0fb415e8110806b2d0459c801b06162cec19e83131572261459f8aeb141223cc3d98069169200ac1f680e480372d1c59c81ad15721ecc03480cd06f202c47618b3301d62ae400d818d0ed201640038dc91b2233c421a81c31cfe2d040128e0b01ea353c336810309de2d345a38b39035a36946d18219186e01a425280cd06f22d2411c863700620fb422182d91e223d840648f4f05fa2cd468383df0e5a00d45dd82a11d26261476e848481630b5457e8b49006201b60068b491682282419e88f3168e01641f6898911fe029c2b48ce701c9006e5a08129168226145a08995168e006c1b881d100421ecc034833d12122d04012810311e62ce40d680cd06f2146c5a488ff0c6e00c42b483b700da11f4058811e8253261459f401b9dba03ac5a080251c16040c5a38b39035a1ecc03480cd06f2364400d89951681006e5a483290c6e00c41f68f4f1e223d841db80c90162006a08fcb3b045604ea081c0cd06f20b345a040f9835a0de4224823709a22d242838031001a004c00a8115077103ae55b8b38819b033459c40df81f203aa066cb471682033411c8995169103360668b410206037c06bc1ad132a03645a48bd30b02110c22e845b01ad01f6172822b00fa160408ec995169101ee03d8aeb18a22d22081cb4101da26545a440ed9682160416640cd968201fc4ca8b49047203642b480df167e244c66f845b08ba30a46e48d9109ee33c40e18e7f0a3613bc1a48ab71af615cc034833d16661ecc21b8da51b461eac07680cd01e600c447980e481db3bb45a0899516922cfc489807f19be110c7a78581011e08146148f1100d22ccc76e8dc91a0e10b403b857b020604743c98edd1b2601a40d68b41132a2d242c080f716662cd4595807f047203642b48b3f1226337c22d845d011e15344c9899718520cf44798b811d2623bc1ef8e0b182e222c072803b01da3a0a08eca6d07ba395444c8b811d25040e7888ea7020e2d345c08e551d260ff2079cb3f1226265466f8b4908ba116c0668581075e06b455b8239029603642b48993132e30a43d98da51b46) (ReplayFast.packedGroup 6 0x153411c800b1c16003c7a781591b222ce46e48f110b0205840628127075e023c0bf8449166633c419e8b410296067c2b48b351a0e0ce47b081c311e63b745e58b2b01660dd41ea808d066e13a46d7802f180e01d4232402f94122cd409781f90c660ad41b2400f967204bc2a4819f167e2d1c2218051001e2d1c2218b39005e0de4765836f1226040a017c03d1666196c017888b033e2d1c2708b41067a003c2218b3f0a922ce40978043167608c422380f50646167c2c080b10192141c1b58569173e1e1c06e8311015a1bb412c88c5009223cc4278be3129204f2056c2b7007a2ccc0cf8b47167e110c0078b3900862cec22380f50b02138419180b10a0e0dac5cf80dd0622196c5a080ad198a0a3c0244051967a0d7c0b083ed006101262a4819f167e003c59c8b47088e167c22180f5064602c41b5834109c202f42838231025a15fc2be888903e23324218816704260eb40fd4043807a2ccc5a08b4708861524023891302c100f60cf8b3f013210844898c1a801f2ce45a381b1001e110c5a7400f807a2cec5a3837109c22ce40d8800f001a110c62780ff016100f601e8b4706e22ce40d884ff04c500f65a0812f001a00c459e83b5168a30bc5f6402f805e00f44898043033e07845998b4708862cfc0b88b41046208fc11e8d3d1676169c06780468087067c5a3844309c62cfc1a080df06f20124017804303c22ccc6a58b4102e201445a384430d122ce2028c0b11676011a024c02f033e2d1c27181531672065c2218b3f0a92025c1a0803d00920bdc177891318362f2c20d837f082a141426b4049833e2cfc02d80970a920a342cf81b4805f016c0a985490092213c017876f00a2016c024802f0ede213c0a9819f168e2cfc2a489ed0bde306447183eb06c1014659982f516ca038a017c02f0092213c0cf8b4709c6110c59f833f19d204140848b6f165e2cca017c049109e067c5a384e302a62ce40cb8443167e233c0ed82e305ea2ccc19e8b4113da0d042398b5f1196238c444802f06de169c59d8d3d029206440ba8813015e0de40234049968205ec0b28049167601440cf8b3f02ca2cf40398a09168e138c0a98b39032e110c097823f047a04c462785a7168a0de4089847315d6277c4cb858f1989014602883791326265c155417b833e2ccc48981e082cb067c5a38b3f0a922ce4097835f02ca00c2024c19f168e138c59c8197167e016c2a48231088e32c45a08b33005e0124336865b035d0126599819f168e2cfc504805106f201245c083a480a3244c028402f833e2cfc02d823102a605ec59c8b47088e110c271834119d2065c08288cf03b60bdc017805b02a608c42a48277033e2d1c22184e3167e0d046748b39062e15fc0dd402f805e02c402883ed0d3d031659c812f167a08e42c080c48283110c0a041c1913223bc08d413b9dda04ea0ddc24d055d066e02d8b3f002e108401f41479b922cec6ef86e1028d05de3038b3282db382c0128e0882ab08c42c0830d063d050e0978a9900b21bb45f64141889e062a09dc177069e29b2062c0c505ad04c62758459032e169c07f412f825e26145a0412f968601a448981e082432cf433487c1111e264c4dd402d967a00b4447407f80fe3724090406b98a6258c502806a824715346bc40658596019208dcb411dda070208bc117025e325a077c099084203ba083ca6d1896062a07ec581014103e67a7819b07de046a058cb41005302c459980291686261448981e0805302c45998b45008a160459e8379185e00a4523899301f22efc4dd802a81f308c44c280d904e22cfa058c0450b020de4023cb3d160e1cc43998bec808b3d8401486e10b02382459e857d0afe3c441bc8dc91d4e377c0a181d3167e3b745a08eed008a2ccc678806902962ce415c80b11d26353c0838047008a33c40e18d90808f06ac2748abb021a06e40988f4f199a03e40148379167e2d045048b330b022cf432d8b39088e012415c857d0afe2f54118854d02a609dc1a08bd709c220e427c80470836244c0968b5281f335ec07c85731b2103e60148dc91d4e34d415d8da3186e05e409d40498a9a24642d389df12262eda023ccc91712012408281ce808b074c2c08bd51e220de40228b3f005202645a28b4111e62824776854d1dba37243708ddf028608c47048b3d1e2224345848cf30162353c08380fd0e26011c48981e0808f05146bd807317562e3c4ef8913037603e413e82811256011a07ecb4312260782022ce93008a03f400b8b3f084213841a086ab111238e459c40fd96862d1438980291b921b846ef81431af611bc21287950b0238246a78107002e2cfc7768b410a9a3d8411883791e9e04340d5812301fa0134683410d9d4e32dc76e84e9157606e40c6879700320fcc2048140809b3d3c75380291b9235ec23784250f2a353c65b86e11bbe050c0838edd1672364418c8661049e0e140dc816d0e221e5c026818b02aa312a022c029167e02645a0854d046215f42bf804517562e3c158810d099e13140e280d9040105167a7802919e602c46a787851ec23724753852d035636bc274814502721e5c699818b189629b477f8f0116e2104c3508c071b2215ca0e9c9851681062e7b08b4516863d3c389818a838f0dec0bb41c1870605143c784b4837b3a9c1438d3302ed06e676e8eed070d06ae59d8ddf17e9)))) (q (q (ReplayFast.packedGroup 6 0x3d847768edd001e3d3c7888a99012a1bb439884bf00b21b045998cf301fa022c7048ccd0776120c08d818d0f2e0d9c0c58da50f660ba462540958016243c5f68b4080fb3a4c09982cb03821e5c0c58c4b14da3bfc7808b71139a274c0e886c1180e1cd470480a119e101c60be80491932358c70480a1076501267538b4114123bb40178edd001e3d3c78884e903721e5c0c58c4b039629b455d87a11d2624341f3403d9a0e2cec0978713046200bc59f8b47167200f42248a2f00922f1c04a809306d620a45a580ea80932cec5a3804502d601f201ec01902b6016c0ac879516761b846ef8dc91b22341c1258a39183e15ec005802f167e2d1c5a080090cd23d84097871314123bb41188edd001e3d3c78889131326265c096804900fa2f1c01e894912a235ec4ef8d9b028e21e4038800b137619a40178b3f0a9a003c097847513d62a6475089af13ca1bb41a183510fae32f450d40719d2604cc16581c10f2e062c6258a6d1dfe3c045b887a1139a274c4d581d10d8216ac03887348093016c59d823100162d1c0178b4101b215a400c8d911a0e092c00486691ec223cc097871314123bb476e800f1e9e2ce46e48f110d0a2f8c5398a7114f2028c00c812f00b62cec118800b168e00bc5a080d90ad2356c36088f30d0a29c45398be302b605643ca86e11bbe37246c88d07049628e460f857b00123d843898a091dda3b740078f4f1e222f1c01e8d7b1b36051c43c80491d2604cc16581c10f2e062c6258a6d1dfe3c045b887a113a626ac0e885e30b5601c42ec40a3808a036c5f682590452028c0c78193191238242518135113e25c42ff40a382b6016c0ac879516761b846ef8dc91b22092c51c8c1f0af605f4005802f1682002409787131dda003c7a78f111af6366c0a3810d00923a4a04ac00b16822fb4487409380b605643ca8b3b0dc2377c6e48d91049628e460f815b0af62d1c2c08e09035621e42bf857d1ec200bc59f8eed16823b740078f4f16723c44749868902660b2c0e08d7b199a1e5c6cd8d35011f062c6d184ef1896068c536407d82b6016c0ac879516761b846ef8dc91b22092c51c8c1f0af6002c3348f61005e2cfc5a38b4114123bb476e800f1e9e2ce40978f11008a05f403e815b00b605643ca8b3b0dc2377c6e48a39183e15ec0be802f167e002c5a08a091dda08c42a6800f1e9e2ce40978f11032638240d5810d1d262e04047805b1612244c59982f5130a2c2459f8e970132346420e814d080601bc06580a914f9023e5998099008501f66bd8d9b028e04347498b811666051403e8e0880e31ad46794049801619a423a85ff127624e4487887f044e2fb201ecc05167100666ef805b1b923644683824b14722cec3708019007a023c6b1403d9a0e00645e3815b00b605643ca8b3b0dc2377c6e48d91049628e460f857b001619a47b0812f0e2600bc5a38b411dba003c7a78f1110f200f41bc85811c12023c66681331d2624344c985ff132e24cc49d89391376385451785d6807b016c0ac879516761b846ef8dc91b22092c51c8c1f02b615ec43c8019178e2ce45a385070332061c7b0802f167e2d047768edd001e3d3c0978f110092016c0ac879516761b846ef8dc91b22092c51c8c1f02b615ec43c8b3900162d1c2838187005e2cfc7768b410a9a3b740e08e5502360e1c7498409077601c46028ecd07e200f466640498f2e062c625804900b605643ca8b3b0dc2377c6e48d91049628e460f802f167e002c5a3854d1dba2ce424182cb00e20eec749872107e2333470481ad00a21352024c13b14da3bfc78084090826146c7368d7b07e21bcc0248b3b00162d1c7368d7b0a36016c5a086e11bbe36440978dc91d262a6448780931672002c5a385071d9a0dac749802f167e2d042a6803c8127024c6a0836719e62fb439880588127016c59d86e11bbe36446e48b3319e22cac1b34049809204ca047cb471a0e016c59d8ddf005e2cfc6c88dc907660fc417a84211cda244c04940519226019a01ece0902da06b402784d50b3e019a00cc15b00b605643ca8b3b0dc2377c6e48d91049628e460f857b1ec200bc76e8b47001e3d3c788804502fa00f4274805100b605643ca8b3b0dc2377c6e48d91049628e460f802f1dba00f42748ea71b5e061c59f800b168e2d047768b39011e0f140c3805b02b21e5459d86e11bbe37246c8824b1472307c0178b3f1dda2d04118854d1dba00643c28c9b08123a4c52c8a6d196e0fc4051408f837a071c5368abb0d3a119c2048e930a363a840218d7b07e20122028c1b918961e5c0744049999a38240508b3319e22e1a021c05b046200bc59f854d168e2ce40cb84eb171e04dc14d850509aa0aa41c0837d111100f66ef805b1b9236441258a3900162cec5a086e1167232646b18e0903260fc2017c9851681002e0058b3f130a2d02005cb3d0472002c70581591b222ce402d8dc9007a1e4c5a38581035a141c1b58043166633c45a0808f038639fc2648d4f0a66287c108882909aa35ec224845b075e15cc59a8d0707aa2cac43c8c73130a3d840a58b41067a2ccc2a6800f1e9e2ce47888edd02663a4c4f68397073a173c479891316f60ffc06c809b0ad200bc34383911675010e01e8b4716722cf40d685810a9a08e404a80c31226039201ecb47025e2cf401883ed00b6024400a80131d4e) (ReplayFast.packedGroup 6 0x1e5a0802f167e001c04c854d122610840374007800e00d4006c00900160cf4523812f185e31b404f8068800f016c6e481591b2234241258e7f1a9e132400c800d1af6366c0b98879166a008c00e8349080a00140178edd168e003c7a78f11007a3a4c032879700862f0c2738913008a3bb401080230b3a2ce402e8b470a0e003c7a78f1100b637240ac8d91049639fc6a7802f1dba35ec6cd8173099221e40328797059604bc00e8c7f167e29b4625818b02d20d4c1a580f91bba0f1c5ae821b08563bcc208800702490116776813e8087244c749812f00160cf40048c2f004600741a48405005e3b745a3800f1e22291c6628043109e0404776836b027d010e0178edd0596002c599865b004600741a48405168e003c788813d06f23bb4536813f18960dac531818a807b002c599888b025e0cf40048c2f0cb624344f689931532173c0ca8de5148e26ec2df8e60801b00bc59f801906762ccc2a6800b168e003401e8e9312260ae4021836f070234f444480e4807b016c6e481591b22342412584c91cfe353c59c8019168e13ac59a8b33067a30140be8ea7001a065c6788023003a0d24097802118fe10140028009005e3b740078f4f1e2232dc022800f1e9e3c44017805b1b9205646c8824b099239fc6a78b39180a05f42028edd1d4e32dc6c981b90f2e2cfc19d833d0a9a2d1c1b78d3d007a0fb40488889024e2f2c20d841f02be3bb40438106807b016c6e481591b22092c73f8d4f167230147538cb7099205f455b812f0042007463f8405005e3b745a3800f1e9e3c4438e81310b4e3d8403181391bba2aec51c803c808b044c07f8c851ec21c0c09c8769157602cc2c8844c808700240058b33148e2d1c59c819709d6196c5048b8102320ae450889ed121a301419e88f315d604bc08984d503ee012c4ae806b110224bc0fa403d9932109c0ce400d968e0dc41da800d09d62ce40cb8009067a04bc0898bed0e1204c46424039805e2d1c59c866103350066489802f167e02642a6842100dd00260178b3f168e2cec00c802f167e2d1c59d800912260d4a00ccb4512260d4a004c02f00b62cec37081590f2a377c76e800f1e9e056c6c88dc91e22002459a8d09049628e460f857b007200640be8e09035613a40dc8797007a00bc59d800900722cd45a38045167e08c42a68b390d4e198448980e4807b2ccc678803d00b605643ca8b3b0dc2377c6e48d91049628e460f802f1dba006470481ab09d22cfc7768b41167229b40a88eff1e020bb41968413030900f6625818a80732cec0048b3500922f1c0048d09025e1c4c0058b4716822824599865b00722ccc5e38009166a002c59d815b00b605643ca86e11bbe37246c88d09049628e460f857b16720c647b0812f0e2600bc59f8eed168208c476e800f1e9e3c441db83e1014a382414e81ab10f2222c60280f1077604cc241811b1d261e5c4c98a990b9e062c4dd8c4b054e072201cc03917aa0c0c049403980122cd4684815b00b605643ca8b3b0dc2377c6e48d91049628e460f857b1672301410d8d630099002602d8b3b0dc205643ca8ddf005e2cfc5a3815b1b2237240048039007a0124678403d838628e401e8c1f1c1215ec2c0815507c235ec2b98147009900f60ad805b02b21e546a7857b00722f1c0048b3b00162d1c0c18b39063219a47b0812f0e2600bc7768b4104623b740078f4f1b22372478881ab10f2010c0048039168e2cec5bc802f167e1a9c01e80170709010e5998cf1180a35ec2b9804300b605643ca8d4f02b615ec43c8f61005e2cfc0058b47168228247768edd001e3d3c59c8dc91e2215f41818e9302660b2c0e08c070f2e023a021c043076e029414e80510016264c48789bb0285014674981330596070460387970a36069c0c5404d90f2010a024c02f167e2d1c00b805e80872ce40058b4706d6060c5bc8507063200bc59f8eed168208c42a68edd001e3d3c788803f036209b42c682a909ce05e472a87970316312c53682cb00a23a4a01fc02f167e15345a3859f01c900f65a38661167100e60048b3b005e2cfc0058b4700b63bb45a082310dc205643ca8ddf0a9a3b740078f4f1b222ce46e48f111d4e011400c8e09007e2cec0058b47008a00243348b41141236440e18cf319e200f45c0802f167e36440e18cf10d4e016c04c8cf30ba6002c5a38b410462153459c812f13262a6448789130b9e2fb406b8e8701ca265c3768731036202fc02b8b910eae00e45c7820f09860a040ff403f811a353c0d584e9009206e40c387970316312c536815102761a742338409065a2aec28d8ccd1d2634d475080431af615cc67889130d4e1984072403d967600bc59f86a7003238245a3805b1dda08c42a6800f16723c447498421002e198401f804c803300bc59f812f07c200c2004cb3b168e016c37081590f2a377c0ad8d9116723724683824b1472307c2bd8019007a0de4038803d06f200640ad805b02b21e5459d86e11bbe37246c88d07049628e460f857b1ec204bc389802f168e2d047768edd001e3d3c59c8f11178e30146bd8d9b028e21e403e805b02b21e5459d86e11bbe37246c88d07049628e460f815b0af62ce4097871300322f1c6028d7b1b36051c43c800b168e00f40048b3900162d1c2838379005e2cfc2a684491d0e2d2c766859e80132be40178b410012)) (q (ReplayFast.packedGroup 6 0xe4c2df8099168223cc575854d0806005c0df801f01a600841bc802501d61f7422481f90dfd00ae4c98b40803b001c004812f001630bc5a0867117d900665048b40800f00bc59f805b067a02640058b4716722d142278f630006001476e800f1e9e05646c8812f1b923c4417d80070d420074336865b0cd219cc039801919e62cd46848177073231fc6bd8e090386068403086610cfa108c03b80b5016e13240df83bb01d6167c19182f110f215fc1e48ddd07b60d9c09c401d800e00745a0800b067a2d1401780170042007c398873317d9007e017805b168e2ce433081bf18e22cfc2108099000a00240158b070f02048c5cb401d800e2d1419e802f00b6005c0108b3f084202645a080050012002c59a8c97114e39a400e800b16821ccc3988bec803b00ac0918399025601045cc801d0b25001e489801f168a0cf4017805b002e0084003800b168e2ce427f8661004e06a40b781ff077a06fc63882fb167e108404c8b41001215345e581110182049c20682f10ad20b240a7848f11ea33044c98bbf0059009e0178b3f0b3e397a010cb47089e00bc59f8b3906f202ac31b81b10229001e59a8b410016002450481a50bd2229c334833d000e2d045a38b45089e008c2c082cc800f001c0178017167e108404c80050a9a002c31f82e500f1001e4f487cd17d9000e004800b00b600145f88b410006045c0178b3f013200840ad81590dc2377446680070af62cdc350812f04fe2ed46308427191215dc6f98edd168e003c7a78d91167237247888027168a3d8c2278eed01da38242108017008200cc5a38b41001200bc59f854d167204bc46c8961121a24f4071825104ba114c5ab8b3502420de401840339d26226472a8797117604a41f78cd1189629b416582e107960dac0298d7b00fe366c6798d07004619841bc8d3d105203aa018c913023d009e523812f001600246178b41004e06045f64027825e002c0048c2f000a15dc0018bbf13760e4c1da8031168223ac0048aeb005e2cfc04c83ed004a009c660403180162d1c0028bf1000600bc59f871d01da00245a08117013215342108b99037e164c1bc89130199009e5a0802f167e15344e68bca804b08fc5a08009005e2cfc053863317b62cd2001c00517e2000c0048577084e37d45a0802f167e15340058b4716660cf432d8aeb11d6222c0188025076e0fb40488bcb0dfe1f744c987fb004e26ec7154025806200940058b33111604bc004833d185e2d0432d803306f2164c3998bec806704bc0058b47000a002419e8c2f0aee2d044758aeb1be600bc59f854d004e1f744e6891317da2f2c1da825501c900c65048b40804f2ccc0058b4716720014004802511162d0419e8aeb0aee37d409786310ff61fdc3ff80c703661ccc31b82ce804b002c5a38b39000a2fc45a082390b0200940138507009e00c40058b411412009400280090aee0cf44758aeb17e2000c213802f167e153402240319d9a00fa013c00b1682009400280090aee0cf44758aeb17e2000c213802f167e1534097803114120112010c00517e2000c0048df31bea20ec2bb878d084e2d040178b3f0a9a002c5a38b39025e010c19e8aeb11d62a4454b85ad004216040d6863f01ee011401840218016010c5998b4700b62ce40028bf1111604bc54b8a911532196c2768003001237cc6fa883b0f1a318459b827f084e00bc59f80210a0e30141b5859d15160e945838455006e00cc57d8ac30e9e2d5438e87b713c60edc3dd83ab0d0d0086704815b02b2016c3708ddd119a001c2bd812f00862a647498899001237cc6fa883b16822a5c5488b3319e231842138c89071e00bc76e800f1e9e364478882e10042009c0dc878b1a121e5c2c8810b1dda04fa022c3ed012226240ef8bca8087002c5a384ed02b605643708ddd119a001c2bd8c611682109c644800517e20e3c59b8009005e2cfc76e800f1e9e36440978f110132045c54c8a91152e3a4c210804111321c647538cb71b2606e43cb801d1c12010c004800b00b600145f88b41022e010400e8e09001e3d3c788802f02b605643708ddd119a001c2bd8899071e3b747538cb71b2606e43cb8c61084e32246f98df510762d1c6c88b391b9200840138661033634246bd824b1b361134776813e808733cc5f7807f1dda04fa013c0091be637d441d8b410f1a16b4002857704fe109c005802315f602e45aa40239682011c0044021968200240058b35192e2c1457d8046803b00bc59f800b0c7e0b94077400782b21b846ee88cd1682353c03b85431c1205b40038b3900162d1c017800517e22d040048b3f1b22045c638815d05ca341c6cd8d7b039a03ba003cb470b0208e46c88b3900b6372467883b30ae60c4c0db8d7a800b2d040038e09000a213c0058b470b0208e4004802f167e1534097891302fe2d1419d8889007630bc5f64005922604bc0058005067a00240038e0904722d040b68b470b022ce4617802f167e009c50482110a9a291c2258cc503f2277c5f6886b0b7e00ec03a806c800b2ce40058b47000e38240d6858104720014004802f167e153404c863f18e2058c17280bb16da03f459a88f91682039c319809d00420074615881a804300240058869156a04f200ecb35000e3824002800900162d1c59c80e70c6601ec04e8c6480332ce40058b47035a160411c80bb004d) (q (ReplayFast.packedGroup 5 0x3d3c0ac8d91167237247888019002a2dc4592809712262f2c20c801b0002004422d801701f60dbc4808171166633c447a8e0903861f7464c84c91cfe265c3198c1f13760aac6848879006e033c72a80e10f3235ec3cb848700ce0e340c58e931d760fec625401b802a244c776802f167e016c04b854d1796020c74a8b71078204bc0058009000e30bc5a08aeb00063b740078f4f02b605646c88dc91e22264c4cb8bed177e26ec1da8d3d031204441398d7b05fa055c67f8e93003638244478c990c1a0de44eb802113ba004c06680d1166633c422484f50b8603545f581c30ae6188c3f382251cfe01dc2b7869905e6226436c8e5519f6355c3cb8951027d006e0178b3f0a9a2d1c2c0808901c9004e0098026802b002c0158b410012001c00a8379025e30bc00e8bed0e66007a00ac02d001600ac0178b3f013204bc0048007185e291c6628b4111e60064575854d12260074009801b002a08fc0128115023e00d43ee8449072626ec0fc85bf0dfe2f2a00dc02f167e15345a381bf01c9004e0178b3f0a9a2d1c009801a805b00ac5a38661167100ae0058b41005e2cfc2a68b47166600cc39980370056004c11e8913007500ae599800b00661ccc01b8181001a34240978009000e30bc5238cc501aa170c32d85bd076a222c0158b4111e6001435080191dda2bac0178b3f0b3e00c401e8b41005a002201ecb39025e001c31b815b00b637240ac8d9119e2070c73f8003183e15ec5a088f3001200bc76e8b3f001e3d3c7888909007a2d04004812f0e0607e44098449015d00f61d887a10dfe12b474988991caa1e5c0c58c4b14da0b2c403819d08ee112c7044031805e2cfc2cf800b1666196c2a68030806f00245a383790b022c1a019c00b025e00240038c2f17da2d02015c12f001600240038c2f16822fb4005802b1666222c0178b3f168e2ce40d481b10b3e00742a685c3006200ac0c0800d1a1204bc0058009000e30bc5238cc5168e2ce400e81b30b7e2d040d68b33008e2be457d888b032e2fac02a85c306f223cc00c8eed15d600b40078f4f1e22016c6e4815916722d1c0d68e091b22001435081971af611bc4cf84c90006326473f8c1f10f200bc76e8e550f2e06a40d8812f000e2d0459f84b30066002c599888b19e22d1c59c81971af606b47048ba303662d04002802f1dba003c6c8812f00b63c440cc82a7007a26dc74983fb027e312c1b581411c0d00ce1d886ff095a3a4c165813f14da312c0a0818b06d20452018cbcb171a026c5e6402d8c56274c3ee402b805e2cfc2108019025e002c0048007185e291c662802f167e2d1c59c81a90362167c00e81b30056) (ReplayFast.packedGroup 4 0x5a0811d1226001c6848b410012002c0018001000a00bc5a38d911672016c6e4800f0016000c02482330019003e6ee8a39038633cc6788c05002e31c43308d7b008e11bc1bc800f133d001e59c8003001601745a385070002002402d802f167e15346c88dc9049628e46ee82310092049c1448d7b000d002e0018b4114120004004805b005e2cfc0058b471b2204bc6e48b351a0e069412585e912a228e46ee891306a62d1410f8c848007244c0178b3f00162d1c02d80011b9236440018d07049628e46ee8231166a2d040048a09034a17a4453866901ce1534097812706a615a45a2802911e6291c5f6810f06661c2467c4003800200140178b471b222ce402d8dc90022244c0178b3f00162d1c02d8231168200242a6812f024e0d4c2b48283168a00a447980f3089207e4001809115a22f2c5c78d7b000e34240408b32800700bc59f854d01e611245a08b4706a62d1447980090462049c145856916720c64042803b0a02000a008cddd1472070c6798cf1002e31c43308039004635ec1bc846f133e244c007c0130d41001e0008d9100b637246cd842c80071fb45f64001801600245a08007025e30bc5f6800b00022cd45a080090cd2283431988a70bd21a92000ceed00122d040038aeb0006016c0178b3f0a9a3b740058b47001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008088000000060000000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008088000000060000000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008088000000060000000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 173, 174, 207, 211, 219, 234] 0x40008088000000060000000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
