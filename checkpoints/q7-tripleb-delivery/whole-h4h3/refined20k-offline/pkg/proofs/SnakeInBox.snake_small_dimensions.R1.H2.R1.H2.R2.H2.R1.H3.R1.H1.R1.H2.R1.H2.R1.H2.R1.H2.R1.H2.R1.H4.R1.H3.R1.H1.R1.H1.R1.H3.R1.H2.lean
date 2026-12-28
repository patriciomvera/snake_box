import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13583a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1328b4)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11b806)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x19226444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x117e2826c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12d82a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x126645274)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xcb58f240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a2340e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x114e22442)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12581a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbc5712e0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12363f272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1422741081d)) (.fork (leaf 0x19a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120890)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc024e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd85a9248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x109e0c264)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb956b236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12163b272)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1298a2)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb155b2b4)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdedb624c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c440871)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e88c)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde13c1780f)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc29833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5388)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a8d3)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1368bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x1021e43a869) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11d80a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61ec3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x19a2b44e88d) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x10a16f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe0dba372)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x10815d) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc8589310)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3b86f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61d439853) (leaf 0x146685286))) (.fork (.fork (leaf 0x109147) (leaf 0xe35bf24e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124898)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12b826)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8569236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122894)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12681c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc157b2f4)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb024a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x87)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbd5732e4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a8c4)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19416825)) (.fork (leaf 0x19a2744888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a824)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11c63126e)) (leaf 0x2023846f8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a433829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xca58d240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f725e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf61dc39863) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe45c124e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b42682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd95ab248)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10a60d264)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c460881)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba56d236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61b43584b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2444688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x131832)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb255d2b8)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x13e2744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1348b8)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14585a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xe21bc2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdcdb224a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1021e434859) (leaf 0x14a864))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125e44274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b435865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x19a2744680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10760740c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023e4748d9)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb6565234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x145683286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12789e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x11620c05803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc7d8830e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12f82e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1d439833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe2dbe37a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da394568a5)) (.fork (leaf 0x17627c4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10f18d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x108e0a264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb7d68236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x122814)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xee15c1b817)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3ac738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x117e2844e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14266)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12d8aa)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc0d7a2f2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126e46274)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xda1341680d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdb5af24a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbcd722e2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13a844)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d439865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11be3026e)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d81b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1ec3585b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc9d8c240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc037e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x109e0c416)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb9d6c236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121e3c272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x103e003fe)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe95cb252)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x13e2744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x134838)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc2d7e23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x101dfc260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe6dc6250)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b1360)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x5602c)) (.fork (leaf 0x1021e43a859) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d88a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x125643484)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xde19c17827)) (.fork (leaf 0x15a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x108175) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5d64234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c43786d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12781e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120810)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2026a)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd7da8248)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10960b414)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023fc778df)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb8d6a236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1035ff3fc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613425843) (leaf 0x129822)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12689c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11e80c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac668cb)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x4e01c)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbdd742e6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239454869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x19a2b44888d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a8a4)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x138840)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x108a0f) (leaf 0x144681286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3585b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcad8e240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x141852))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd9dac248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10a60d418)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbbd702de)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2744688b) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1318b2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea5cd252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x3bc3f8700df1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x107145) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe15c0f817)) (.fork (leaf 0x15226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1025fd3f8)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0xe618c29833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c728e3)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4b817) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x1021e434839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf5de4258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125e44486)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd5da4346)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x132834)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d5254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb6d66234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683504))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1021f42e83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbaa223c4471ab5117e2238d5887230e44473445b8dfe1c420acc8db0c4e056431244518bba088a0d8c8dd08ca06c2225ccff08123402223cd5504a2355a21cc45f11d910b62f788ec8827104c46b44298f9e2122210c8e303be08520dbc1b711b9104e4bc85a083ff2dac0ff8b6c843308644714215842a238a206c3f912aa0fea1f8c6ff10850bbe17788e6843f087c47143ef895223ba1f6c2a3053a08321f5c55311d10fa647088b10cd90f460a083f2879b23bc32483af9122220a1c9c62b0c5e0e4a1d1c23b0baa180c2e743a1843e252410c41b1836223721cfc6850c621b121cec6ab0d5e23ea1cdc88711dd0e661d484b087271dd41c943958f321e5447d43938ef2088a1c5c8e1099a01d40f74389899a12921c0c4a506f30c5c18a820c86ef0bd417d821286d735dc6c34295852a2f421b3c295179d0d6e14a8bcc86b30a545e54357852a2f2212cc25915bd0d4612c8adc869f096456d433984b22b62199c25915ad05160a28ad0865f0514567432d828a2b32194c14515950c960a28ac884df09bc559431b84de2ac218cc26f155d0c1e1378aac85ff09bc55542e580162a8a171c28914990b861448a4a85bf0a2452442dd8512291a16ac11b14550a0e1418a1a85870a0c50c4285850a2832145c2851415097e4fe828b04be27ba160c28b13d504b6467812c84d709ac37088ea857b0c4410642a991ce117c153c27f05cd0a662da85b711f50a5e5f28be705030a044734295978a00045e34293956a178c55b42918cf219ec33e867f04461c8439288fa851f06b446e428791ba011c47342718fb61f74107407b8abe01ec470426f954e08ec5544145958a2b1c0a1c8dd0286051447085f111d9098655a8937156d09765708ae304b705d446e425995a608fc56a411d95262a44532893114cd036653d80d88017002c5468a7b04aa002c1368289151a047451e8a4d14ba002c144811b151a04745478a7314ea29945338a5914960a3c51d4255925a294208eca7b1466248451a400b852204741448a4f04da29041438a310506288412d825904ba09841378255001636146c189b08017002c4df425584aa2732137c26f13ad098613089e484bb09744fa425984b2281212dc27114250476144826d02360a0c1428a63149a28f451f8a35145a286c506829304be096c4f689ef13d2277408e89da852727f44fc85a685230a24136811b14ee29e45328a67051a29745268a3f051f28ac511891b14490a365338a6512522942145c28b13b208bc4ed428b84b62772144ca43047a2912136c11b050e28ba08dc289051609b412f825b13fe28044fc89ed13de27a44ee811b13b50a2e1428a0e85130a0c50e4287850e0a141388a10850f0a0c50f4285940e000c5044283942a08e450b427184b209b4501425984ba09644f9425d84c209744f1426184de09844ea426f84de09c46c18d81135d09c600589bc84df09544e5426d84b2097c4f8425984ba09644f0425d84c209744e9426184c209b46c08d7f135909b600589ba84c309544e4425f84b2096c4ef425984ba09644e8425d84ba097c6bf8d7d1355097e00589b884bb09544e3425b84b2273c12d825d1af635e44d3425d801626d212dc2551385096612c825b1afa35ec4d4425b801626da12cc9c504ab234c4e0400b919e26ca004c00912de002a129c00912da002a128c00912d6002a127c00912d2002a125c00912be002a003c009129a002a002c0051216001a11fc0051212001a11ec005120e001a001c005120a001a000c0011206000a11dc0011202000a11cc00111fe000a117c00111fa000a111c8d511a223da109c8d3119e23d2107c8d111aa23ca106c8cf11a623c20f6c00b119a00220f5c8c5001506e645e800a835f21e400541a58f6e002a0cfc7b50015060e37b800683031bd4003417f8de6001a0bec6ef000d05ee375800682f31b1c001416f8bfa001a0b5c5f9000d05a62fb800682b317d400341578b9a000a0aac5c90005054e2b3800682a31594003414f8ac6001a0a6c54b0005052e2a480068293151c00341478a8a001a09dc5290005049e2938002823b1494001411b8a46000a08cc0070a42001208bc0070a3e0012080c0070a3a001207fc0070a36001207dc0070a32001207cc0030a2e000207bc0030a2a0002079c0030a260002078c0030a220002077c0030a1e0002074c0090a16002a073c50500110396281800881c7138400440e189be002206fc4db0011037626c800881b711fc00440d788f6002206ac3a30011030e1d08008817f0e7400440bd85320012055c2970009029e149800481470a34002408f85160012046c2890009022e143800481130984000408784ba0002042c2550011020e129800881030554002407f82a6001203ec151000901e60a7800480e70534002407182960012035c1490009019e0a3800480cb0474000405f8236000202ec11900010166045800480af0214002405581060012029c0810009014603f8004809f01f4002404d80be0002025c05d0001010e02c80048083015c002403d80a6001201dc04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb0c14582c10091147e2f288de8a1314ec01a88d68a0732bc656879d11d10e0647784c9070113ce6448c8b0a2214d21fbc8ed09920fda236c84708da239a231c0010a3d018611c807500c10e1e28188ee84c7000413383ab04c5047e11d816d027e047a004c46300120e1c27985088b9725fc3c9421b91c6123c4a1821a895f237c33189750cc112a647784af129212a2256c4ad11dd129625288ee8b9312bc47743f387e623b22e3c67511c1171633888e08b87197c46f45c18cba237a2dfc67311c116de33788e08b6b001c36245ab80021b2a2d4c7ed11d5169e40c88ec8b47094445f450184a61402067c0cf11ad15a611e85688b430004131424b84961ee22cfc71911c9167638b88e487cf0f9c475459b8476047a1d2c24b0749166611f85fe8b2f08e403040c98192235a069c0d311ad032e06588d6819b033446b40d181a2235a164c2c911c900961178024836706cc46e42c7858e239214dc00505350f961f288ea89030fd447643fd87fa23b21fdc3fb11d90fe61fc88ec849f093c240418f831e236a0c4c18911b5016e001805a830b061446d418b8316236a0c6c18d11b5165611d85ce83e307c447041f383e6238212bc00704ad07d60fa88e085d30ba447342d185a22392167c2cf11c90b2e16588e48b1b1fc447545818c52236a2bfc62511b515f63f988ea8af71c44472457984a6230a2bbc71511c90bc617888e685cf0b9c4734575801223222b9c88111dd15b634f88e28ad7196c46f45638fd223aa29fc88911dd129e44288ee8817220c47743a1894e23ba18cc21b11c5087610e88e285bf0e8447142858012142201bc40b082223e201ac037006a239429f88da812b0c6404a8a9b153a2a4c548811d050a025454d8a91152616b2142c8d701ea29ec5408a6b050a09562c78a50812b158c16f8a7b04aa0b7c53d856b0ac602541428a6d14a60b74291852505860a2c02482c113ce24444f4456b85be29ec2b188d714ce29ac04a828484ab299453582550509025604a8a50830f061c46d42b185620adc106456791da133c47681410289012602489fa85bf0b7c54244b7896e352a2b2c4b71a91158e16f8a868a4b149451345238a4628da2b0c869108d09364708077049a07ba2afc71311c90dc6474836d06e2239436e875e8aab34944368d268aa730e417e8c3a8a9708f42a787850ad115265b5868116d9151e644877b1915151600282128a872eac1228ba88a832de45bd8b6b16da2d7c4a58b568a6b1dfc47d45318cda2382166c2cd11c90fde13f83fc87d32394168890f05990bb647081f503de0fec0298404836b06d446e42e58eee1dcc47d42e1899e07ba16ac8e10aba0fa20b0c46502c210ea146c5330e210a26301860b041d091635f88e3048a2384361426f91c6089c247421791c6089c10b826d83d2079c106426185da239a12cc3f711d90516235850e80cb0194044820c823723842f6867b0ce1036639a8731041d02c661c830b1875002e130853104b205141418ac304de0b8416a800b023609b41448aa315222a94528828d01b229445498a9114462894058859b11ad03665158a3f01b22a4c51a85a281b3293451d8a4b14be29cc06c8a8885ab0b5452c82e5023a29ba170c2e5023a0b845398a8b00162a92298c25d15d909865808aff0a622bbc1308af08a630a0c55f832f06a20c6e12e8aea85070c6c29882df15160a0c1708a748a632a8416f8a8514f62a7c549893315210b7e1418a7114de0a34142c25f14a90a0e12f82d514b5097e16f85310a6a0a0c142804904bd14d62928a288a63148c51c404991ce23744fc804913ed14be5db8007177114b65f9800517e914ae6008709180514a665c83911975134e29484d311d634744318d1a8a53239429484d311d6346c4328d1c8a53236c68d84591a39134e68d84551a3912de2698d47096e3512269c4d311dd149e6b382531ad10b8e6b780091ae10b8616a8a5f05c6148c1368a3c85ab0b84293852505a9149e2918a3a8a4b288c46f83eb14490976570825d11c6184457141ef83de2382291ca3300f628d2290c23d0425147e13c82b104c5147642c88408a37237c2f088df111e1ac433045198cc2237a20eccff083a3402207ccff081e340228bc8eb0fde26543f845158cb2237a289cb6b16da1a3446f45119912322c3c188e88a0b23bc440899b110d0af618682bc83ef07dc47044b7896e141447544ab895623ba047c331011e0cda287c27f07e514363e287c7041d142e31388da8a0f096c30488e28a0b227c46f4503911a1ef44444405880a101c10944ff812e026410644f787820efc10640e38e3e1c9c11140e1800a038c070829a89df23a43ad89950eb913b61bb82ca89cf1d5c47444e58fd623aa271ccff104e3402270c7810f0a088a22ac45510ba239226fc8e3048e13760ae83a089b723b413b840508cf0ff449d83f684132dac1048b6c835b18c431a88fa80d72374473846708ca06c417381ad011a01ac10944d98df6083a26bcd4d09aa353a269cd451a8e224c47444c58fa61f4410742eb85d6239a258cb1d1665127636b822289331d7c474448f842e238a243c42311f11216697824f1a6111fe4a382168843238c120842088fb33fc680882d105e088a23dcc5d18e111e6662824b198d117e6a8845e876f0edc25244758cee2382233c8e708ca)) (q (ReplayFast.packedGroup 6 0x322a28cc8df0bb61aac28c415189320544273427d84fa0fca387c6d10b55077615a82af0419076e0ed81dd04191c36471822702ba0862116c8df0cf608b2385c8ed19e2112c3278cf71a0e1b1a37ccbd304d62f52362c4030d891bde36e87f48deb2dac3448b6c8dbf08ac11288f88ba317442ca467f8c6e196c3208ca50c860d6c36f46798cf219fa376c6ed11d91b5e36b859f03021262379c9710b391bc62ef88250ac50e16470867b07091bbe1f58551019508b646f822d044e14642ed88da820f2a4c5488107021a084a376c27d08cd05a60b4851888d3092423482848cff19fc47d459799023252031c0630b2d1bae64a8ca48dcf05cc10a457f808a026a0a3c57f028e1602371c84f10b223ea370c28910811b7e3278cd90d8e1b4e67386cb99ee341a364cd2508de349a363c5f30a52111c2fa831b08be0d4226fc4df11c51b1620088f889bf089c26f46c38cfa088a35fc24911f11af615a82af04d91ade5a48b5e8d53239429b885b0aef157c4c985768d4f216c46d46a589ca05a42be46a191c608544a083188a1714dc2af814b8296142a34fc6d102911a7647288530d2f1b740a4c57b0292167a341c8eb10a61eec341469588860582349c8e50a7221842bd469191c6089411b82de8d1f2284474414f8ad6053c28c468391d619d434245bf8b7e23820f8c1f1127207ca1c2c5ed0b8d08860ef82208223236c0c48935031d043e088810f11f1024e1c2809306c90eb62ab86830b6d0eae1d683ab04191a363ef88ef077b0ef43ea88ec85970b2c4a782ce8caf23a42a6889d11d21b7432b468591d615f42c686d90bbe088a0bfc58d02fe139233bc5df0b8116fe2ab867d08ea261c2df4221813a088233ac823104a088a339c88f081507de47081f5124607da0afc60710aa212a04dc0270136057c012467184fa168202ec05f00ba1292337c13d0b3519b61dd83b9041919a60c2893f030d199e0dd81bf04250886120822702ba0882233c46711d9198e477888d0f86102a330c7cb0f9a083a32fc63d11bd19763ce88e884d709ac36f88e48cb7325c32ccc7d18be31a232bc8e90f2e139a260c8ed080613041fe45fb99c233ca1acccd519620d622f8cc8d193d0ca61948c7e8bd3319463f45e798ca31e22f2cc3f18a90a5e14b8c288baf3054614452f982a30ba295c52f0a5517565b88b868b9f2dc45c645cd873e2d6a2a1cb4516b514ee5a28b6086670ccc599425d84ba2c3a29acaf5161d14b612e8b088a4f2bd458444d386ae17c46474357865217a463d43298652179c63343298586179462b42c38586150c62042c3852e14b46154297852e0b0c194835717b50a5e14b8c168587134c16185d7173d134e25b85d5171112de23b85cf16e511de1cf85cd16b90e7e1cf853b168d0e7e199853516690cce1928333163d0c9612e83251615097617f825d15ed0e5e3558007073d094e35782530f46219c44d88c2822b0e5c08a412f88ee04ba12fc25f0bf50a2e12f8a810516149c54c42ff84be0bfc2698a82890b121425b45f7890a17da2f9c5f30bed195667e8d0c8ca733ec686465199fa342a327ccfb1a15193666d8cec8c87336c675464199520d9a31bcc87193518d66428c9a8c63321c64c462f990a3262314cc5d18e5189e61a8c4a8c4b30dc6254623986e313230bc34f18410a565c982948c2b2e5414a461396d22df2304cb6716f918165b48b7e8c032cec5a845ff967a2d4a005c00b165517f60058b288bf72a0417f425f8bf6097c52b45fb94a629b2171cd5f05c50d466ae82e2865f357c6b1431b9aba358a04ac09516250b0604a8b10801702540058b1485070b0457c40958bf60c6c1a8832f012a0a0c56045fb85822bf22fcc2c115f50b8e6b082e2888f354c22344b79a8612da2fbcd41096d159669f85648beb34f42b244859a3212122f9cd170909149668a85248a53344c29245239a22148a1b3ccb706cd0d6e65a835a88f332cc23c8529197d11e623c8cca8be331dc2f4cc630bcf314c2f2cc3d0a87309c296c29718250d3e5f1834e86732f8419c432d97ba0cb2295cbd906510a5e1ab852b0a5a2f5c14b8be88a5b14b45fb452b8a56301214acba705290c1e5d2830685bb2e8416e452f973a0b0a1abc5d706ae14bc5cd8543175914be2978bba8baf2e142eacb6f0b9f2d642e6cb430a772cc429acb1b06672c1c192c25d15e50bfe54b828a84bb149c12e8333064a2ae454a82fe84bb0974572452794fe134e5298a68809327a4024436b93ce0122171c36b05c6149c6b642e385c635d21b5c36b09a6149c6b544d385c635ca242c4851a5a134c6914485890a34da292c5251a56134c6904525890a34d2291c5231a52134c68f4523890a34ca1b3c3670a52330a1b3c479199d0d6e1ad852919810d6e23c8ccc86b30d642948cbc86b311e4664434f869e0d6414b8bf086b314b45ff434f8a56303219cc339069e0a5c5f7434f8a5a2ff219cc52b18150cb61968339052e2fb219cc52d17f50cb62958c0886530ca4196829717d50cb62968bf8865314ac6034295852a0ca42a18bb4865314bc5e1430786ce0c1c2a18bb2860f14bc5e042dd86b60b742a18bb085bb14bc5df42c386b20b0c2a18bae858714bc5de42c185820d3c04a8abd06590b0612e8ae885170a2c19c8329060e2aea145c25d15cd012616e85230a4a) (q (ReplayFast.packedGroup 6 0x214c2bd444f889e112447c483b9122129a06dc0db11f120de36e88e4906b32941ad483191de1f741e6481d808a0092280c4570a0101a633680688ebb23bc39688910c7a1d723f1c72d0fc502be057820c903717642ca481981e21cac37487ee8fcb23bc27d84aa8af3226c2bc47e384e21f5e44880d18c7a1f5a064c0d1124e03223b1c3b3076a08322b5c8df0fc615aa077c7e511d5029607980ef0c721d8a050c0a1014a0832349c6dd0d251fc6320864281a7009c06947ed8fda1fc447c4817864a0ccc25887171605205664888138f66328423c41ad962e06b458c41f183e223823fbc021003e041c46b85ac8fe73204375c6eb06b51fc661c830918751fbe28686d50b551fb661d8c39060a239a184c30911cd17c62f883588e031cdc47444d98e0213621d0c8ef0742256c25647eb8c1a1f4c41f47e991b6063c489818c8d1f1a3c46f47e782ca059c10647e58bc2215427247e393161452362c6c5020a042c20246d391c22d542a48b5f16e903d646b8a6701e9082629487b10da507fe10481ff11f1028e1f980a307f51d5646f867b04bd10fe21f87548a832dec2a08b5516bd087610e892704290bae473826112a20baa3f0c20d09fe009220ac41511f1121e67f8d01083a121a2f1cb6b0d162db2276c8db044e06220ebc8e5088213b20eac1d503ae23e2095c12b0bc6236a3dcc409084a23b4109882d0f711f7e1b988f88fb309cc14d45938f62339a20bc417104e23b22c8c5930b22083a28fc8eb0a3e158a3ebc8b111150cd619b895106691f361c788e683631f34475404391ce237401f846505d6010c0d847d58eda000c10947cd8b52260c2be47cb8f0a19d43e4c003068e084a276c8e5054213b23dec13f07e51ee600182228f231ba42d5463f848a171a095c12b0a3e23aa0c0c59f029206021c4c8e50dba214c2cf869d0303060411141e18c7e078447040578196015c06641d991de077c1c441d3962e2c640e981d904251d0e0c3807903111b1e05e82128cff059c0c340f5823a0bfc07a8a7a8a1308fc111436b8a120dac3a1450991d60dac67c86550f221b1a141c293160a237446d8af10e2e0a0c5868b208a070dac28185090cfd1c2e1b5870a8f6f0dac36346418a0619021acc5090a060d62291c36b0a4511e628184788bf30a4c2fc452b8df214aa196c6f906590ce637c83388c2f1be430b42c185260b023dac29305050976024829304b902561498094852f012414986f9052d173614980490b9911de149804908ed0d5e02486f905260d5a161c04905261be41618c548a5b0124149852c896f012414984b7170d0cce149804906650c96149804906490bfe149804905fd0476149804902390e7e1498049073e2d82300c00b0c0117fe00585fe86530a4c37c8049065117ce1b585f2890b0dac24245f786d617da292c36b0a4914a61b585288c9b142432646438a12190a1adc50306b50d9e2818cab06cd1ece2848cd68f63142466c426b84d623a23d7c16d02e208323d4c8e3043a24bc10f473b8a822cfc5a4468b8d161a2411143eb87221eac473827f06610d2639c873b041d0d061a0834911f10aae1f588de854b0a94155820c863f0c7c19081ee8b5b2a4c2d68a908f4f1ef433a858c8cc3198410786d50fe917f633085fd041d1e8e47181730f3f090410e47919a0e34242718cf119e90c66471824301220c623c6c04905262c14199478985ee0be447c47878c7a191447081e10482087a3c1cc2511ce311c624877f8aa630b46078c188efb310c6228553181e175a3bdc36b19f21d0432a85f70a521dd622385f508be1dd23bbc5b7131614c231fc63f11bd1dbe42d86e08b8b19f42ab85c48a0b13ec2824419904e1064476472388ca11cc37f86c990a621222fec8eb111a155636a84e480170a4c2fe8555160614f43b7800a8aab0b04005453d8e2e2bba284ccd10d1a334a149cab50a122ad455b853d0526237a29ec12b11b51426475851f156d0dae2aa88ed0d922372024c53d009214241b5453d91b61ddc024872311ae14f41b5477791ca0dac01c80488df31be447447759aca0b8a3b7c2830129033e028804f019d1b660b386d8828b0514476476d906e20d4111476b82e605d442044df91c6024426f476980f6157419a446f915e1f3c445446188de118442446cd8d9a1b942d540f5952603d4548476784fe0e0c19d47658b0a162410746d791d21b5c4724763841e13142f783a28ebf1f0c44546d9804e0092342c8eb11ca088c34286d90306167a3aec8ef1162129a3adc461087519de46f867b0ced1d66431875788aa23aa0bec55f02fa15ea034c27b0b41018e03480628b631a0412f45af8b6216bc47d467f98de320433f46f38de6167a180c30104251d5621e88f88dcf238c12086e68e8733e432a86c70e83341c684844b19de33d2367c6cf0b55073658b81cd163110364768139080e103239ecb050a4d1cbe0ce81108b87237c33e854f04bd0a2e6348c7d1921097e46f85c11302170a08ec25f023a0a2a392c0350a72032a391c36b006a0122390cc43183230b238fcb170c5a2c6238cc8db02ba1aa238bcb1703862c621a6cc89069a322a354c8db0426199c29bc02d02210966476825912a60fea0a5c53702961aa238ac31b06a11c4e26884c9094d1c465a08b488ba30a242e8470f8fb61c3a270cc8909c2) (ReplayFast.packedGroup 6 0x117a06dc2c9059a02fc06d40f584aa03d21b5c4d706d50d6626b885f0e290a4e4648255102d012642f8255119210e41ac86f900920a4c2698c9e852b217c26b82948ef7135c3bd478d919209543c6450389ae140a385c4d70e151ede26b87b68bcb217c2f2462990be18a223dc85f08f5097612a825c852f095446482968b9b095446485cc88ef0954464847686af217c464825508720d5a296c2550a5912de12a88c9096d0cce12a88c906650c9612a8324823b095408e44b1919212c21cfc8c904aa0e7a300c8c90c01002e464800b16762d4a194c85f1192095421c8328888f135c223445f89ae117a480c85f18b123fe4648b3891fb232459b48f790be316a47ac8ef096612fc2e446c38cf61b0a2cdc1250b350b0e464885f04aa3094161477589ae17dc3ba48f3882e08f43b645a9800e23e228fc12b0b52268428f48f18d160622331c8ef0e66198a2e7c5430b9e0b7246cc8db0066234a46ac68b10810996472821306ee099416748d391b60494468c453030d233e42a8846871b214c3e18840850b0e3414248cd87aa0ffa03ec08100fa063a3c0c6dd0f010486090859a907723bc399883a89af135c46688ed1a9a22e46a744d789ae2382466cd4d09a2353a2ffc8c9167217fa2a0cb650a8105a60b781688d031a0410388e082c7058c46e48cb824a19ba464cb2d03c22cba39dc8e116ae2d8c39d48c791de0c3c26687bd91de1ef425248639922218a462c4fb0a7d230e2c98cf68afb23ac411857c9183175429541d791ca084c01781d6917f083427f837900c106c6475882303611e1e5b5820316d91a8632288e3013a057411387868153238c12180a90d4116f647184fd0dcd16ee5498a910b7a16ec47d48bd899a093217fc25505fe03d2323cb4b16be22120f0c1e10c8e238a45dc797116b03642e548b388e630c2453c83504111c0e37e8703041d229603a8330914323ac429857c8f7b258c25542ff85fe16b23c0c8e90f2e126208fc8ed0cda09fc3de40418cda047a01ec03d00820b3233fc8db004e19fa284c3470f0214222cec0350066167244fc2dd16ea2e2a44dc07f0425218e4098ce28f73238c121822705be087c46f81e1075d1ac64318572860f150c2ea852b0a5e1ac216ec43905b90a5621c860516ca0a545bc8617171e189c183847b08e618bc61887f1188e193c62d87b90f6d14ae21c852a913310e418346158872185244bc43905290a5e21c8296858710e41614863931a14fa284c50904251a2e3ac886311c90dfe1bf868b0cf607da1bfc2230d1619f40fb40fd86fe03f4075436b99de23b41ad8cf706d6195467187b719be138c683489391c6090410a407391da09fc1fb807307e5222647184f90dcd1e8e0a083fe80ab0cec02a83308e2330cc3c143af91de1ccc1d7463f8f8e206a23fcb790a821524388442d899a132421688e08433086423f863e88330d3427080030809105e20b841904251b9e47187a3124e1b9a319cb170c662c62443c6f511bd22165bb8b3f0a851f5620c87d48e2b10e467788ed0a762dd45c582dd183230b46218c5918d231f4648881306b633dc32a85430baa14ac2eb85e50bce17c46728cf51a1214a424284470e2a117c2b285230bf7340c68284e319be17ea2bbccff1a0220bc2bb4883987230ec0588300825704ac46f4881800a088a3eac4170fa901c6470824303e601c40f7487f80e60ff2125c773049521ee4718175084121e637f87970b9521de0a183a290eb1924325820e90e730e40718c3a90e3239c235804705cd21be1ba87de90cf219c2ca486d8bde1652237c63d08dd0f461e888ec90cf050c2f788dd11da11ac1f943d188d60f42431c45508b223ac42a88da88732e640358b96812b02545828b0c856f08bc15b843b098a10e242fcc51189e1cdc474457799fe15dc68042338466239a2b1c563133e13920abc5b30b72088a0a6c14d02ae083a1b7c7c311d50da61b2836f06d223e21e8c8ed09960f42323c64711bd21760e081bd11f120664248989107d1fbe476814508d609fc4b084808faf09b43b1859a8f7331b46838c8119ee325441a85928f672bc429a88db16422c8c38b8b030a4d1ec6471809d044e11fe471847f043115d645a85748f4f1b4406c85aa8dc33244649854718ea179a35ac287051d1ac6621855311cd19864468586877b23b426483bd0289184e42a86e08c0b184c3028b6b16da2d8c5ab894b16a90c660ef83188c9b0e44198827911cd161e477840b132214fa2c1c5830b0e09c2321ca7b04aa0472176c2ed11d91906320864c86cf0d9c326432d86ce190a16ec2dd06590b061608b24812b0254593464d8f6219321adc7b119d10d3e1ad8c8d19450ce619c86f9069e308a23cc339183d11ce19c8c1c86b711e43d940af994e0d6a056c0ad015d08ce23988dc80d701ac46f86b50466235a035c8db0d62237a034c88d0cc1010e021806a802b005403440f781ee1fba387c7a711d517f62fe88ea8db303dc40c46998e5a1f5a2e2c5c511c112e637e870e844313ec11044158d1e12e2052c0f90149103e67f8d01081e10522bbc4270f71087610e88e287eb026436c40ab8aee2392046c8ed011a02ac1fa42cb8596239212dc1e104b61a6410a45358bf214d242cc2450d760b7a3bbc77711c121463838705041d2136456853e82fb216c0be483d8dba)))) (q (q (ReplayFast.packedGroup 6 0x343c4738c250aa630c43128c4711ee18a428189010e420b745c586d316920a0c47e40ad98222bc43da80950bfe23fc5a68605112e185c2a48b6316f22e3c44c8473183230cc311871111ee18a447688eb09c633744728cef1a1e3274281890108260c1a01cc8db02c600e447188ef09f6259c2b888d6807b304457887b5012a17fc47f8b4d0c0a225c30b811d0f6623f45a48541171e226423988e511ce154c3128c251862311c47b862911b6114c63a8b550da62e2c16e8721120231bc4948c8119fe340431b865b084a109c3f88835007a164c149877b0a86338c2ea89308073236c47280ad08a600e40b188ef11c615c446b8033044e0444469822902c6238c38480e707d2239c4b582d7062a1682114c5cb0cba0b4c47340e789d203940b188e50e120fa447382d705b20bdc17a895311ba0de43ef40ad993a34ec5c188df0a922cfc141857111fa03d45a4891a8107238c04887b88073236c0b18d3b11de304457887b5012a17fc47f8b3f169a18145c188970c2e238c46f854918ea00e404184fb0152231c3d88a7b0c8623ac66e88d714ca1ecc2d688fd05262d2429d854116ea2e3c5c5889905ba11cc60c8711186623dc311862912e1020e46d81631a76238c46f854911ca33bc59f828311fa2d24041896d015a236c0b183c90ae2234446b40ad99be25ba041c8df167e0a0c47e8b49193a2e0c2a4857101ea246a01cc8db02c623bc47188df11ca2584229896307660ed44b4830f09f602b43f289670106123c07384bf11ae01ac114855100720a7c473496991b623946088b8311be152457887b5012a23fc59f8b4d16aa2d8c5bc8b8f113211cc0b18d3b0bfe181444b861711c633bc6878c9d050623f45a486d317160b7460c8711186623dc311862912da25a446d8163079223442b888d692d3337c49487211201258646f8b3f11b6058c47788e312c213ec4b4497191ae16b447684e314ca152460888e519de2bc446d8d0f11ce30943908553120231bc64086370cb60cb432787b71a0e33dc2c980af0dc217942eb852b0baa2374582871708ed25be6088b8315e21ed404a88ff169a15045c7889908e6327469d88ef0bfe181444b861711ca236c68788e7184a154c3138c31188e23dc46e86291252240439082dd17162dd429d8413128f190c17f84df14c9246e6088af10f6a025447f8b4d0a822e3c44c84730bfe181444b861711ca343c4738c250aa6189c6188413188e14ec47b8b750c52246c49a441395e2236c46e8b050e2e251a01cc8d70f3600e4209496d99fe0f14468857111ad234646d822711a125ae47184ff04dd25a646d89670ae2235a4b3c8e3013a09ba4b0cc111706152457887b5012a23fc5a68b5516c62de45c7889908e634ec2ff8605112e185c6878c9d050623f45a486d317160b7460c8711186623dc3118629126a1c84480495f985a253a1a1cc8919160d0c1a588f891a3236c01988d082130424362495d971e22624adc65d05a5256616c857107d2235a2f8c8e5006617c24aacb2111f90b4e16982c8907f210c4d0883e92a70264012436f8d16114c1b788468cc323bc3e1866092a30fb44a848a5862e22924a8c379002a08324a7cc431201253647788910c96102a4a5c03309d9031606280ea85a70b4c1634299853219d24a3c5270961245e029805906691f7e333891710b9009647282a300490f9e01a80330af50f9647287890fbd02061f383e5091a02024a0c19d03111f7e3ef82d083ab322464587c906960d0c0ea493f85ea0a6a126c13d0499245648a8d008bbf17b441285df0b3319ec2cc493d8d16145a49cc4b1169524de25885428a133224645834d0a1124d667788ed11d6337427189289267159422f49318a56204c2eb85e50dc114263c28508925f150c460492d920231a23bec77d1201228636e88a092372e2c48d408181021b1a495c5931a761dd2494cc7518de247a493cc6919c631f440a492597160b72491c21306ee0a6a363c33b00aa1b1a490c8e500620bec166407180ee01c248fcc810c6e196c3f888350c9e164c3baccf71a0e14a43ba491d91de21d41d742d185a223921aac2790b4100ae472829f004a00ac1aa82c892370b74489c72112010b461688913059d245e25f80548d97193c2c986cb0f6d245621284270425244667f88f31a011b866358c7d18be1b8240dc5ef1035232e0f188ca921f176c257446388c60832237c89108dd0d96187836d013a0d92485c8eb05871b74429889d09c90a5e14b82c30bca24262a98c0e8d071a0c47546e58bae1792340c6d10f2118ee31c863b041d17c6472836d059108565b5868116d9020e10a8083091d0d5e024835718ea151c2f846cf8dca1b3a049c30f06da024a0acc8db0a72216c0ac49078d0e23ea482c2450439240e2f0856a81b7237423288e68073239401c80da8e43309447388e51822154c39048c984da1292341c69d0d05217e3f8864e902f1a0410947c9869a084c1a3cc89068e322a3becc2511ce306c616877c826b3224645834d0f921382090c13502411c3e47580ff022e177c387457d91d61b6c2be438789aa13341c34715847a088a37cc63d115e129a2fdc2970bc917d664483431915135e414882b11f50096472802b004a0b6c16644d398be012201eca910fee00f4109446386f2118a21cc8ed19de33d42fd42558bea) (q (ReplayFast.packedGroup 6 0xb4c3ce85ca83ff0dbc05640d785260d62056c8e511b60b344ac82d700aa22941bb80ad0e8502ce4728c5f06e6239c471822711da23ac2718cdd1706224467782331a1e1a2c06b836f0e1e07fc0b18b7517160b74390890118d2196c63e88350b2633dc6838529090a111c19782e308be15942918d0319ea338c4098c91191204d41a583e5046a07ec0e7821f0166095a0b3c8d70ae1056e0ad88ca81eb06740f740c591de077c27d87bc80ef01dc2c540a9906a204c1b3835b0c9e1dd203bc8ef11ca238c03b84fb0152024c47340a998222e0c0128af10f6a025447f8b3f169a236c470807711de238c0ef84fb0152190c3d988fd0e762e3c44c847311da231c47584e319ba29ec2ff8605112e185c69d8b5719de237c63a8d0f11ae29942d682930c8e150c5c582dd18321c4461988f70c4618a41034077818a01dc477802511c2239c073c8db11c62394019845305a61e742e588db044e23940198453099a1c241f4895905ae0b6c45283f50ec602b44698228818b235c2b840ad82ca059c05687e680ef039c5c1802511c2238c69d8b5719de23b44758cdd0f76138c03b88eb11da138c66e8b83004a34ec6778c1115e21ed404a88ff167e2d3453282ff0f6623f439d8b8f113211cc5ab8b4916be32742ff8605112e185c4728d0f11ce30942a98c310c4e311c47b86291252240439082dd1716104c442407791ca236c0198233108e1a2c64e8c1115e21ed404a85ff11fe2cfc5a68605112e185c5b18d0f107e1c244738c2507d22564164855305b6074c3138b7918be2e3c23d889908e630c462388f71252240439082dd17162dd45af8b4911fa1ecc32180f50b1e01dc12180c481cf304457887b5012a17fc47f8b3f169a18145c188970c2e23bc01288e111c6077c2668d3b16ae33bc47688df18ea236c687816301ce0c3c27d87b10f7a02a446b8a6511d6337453d864309c616b43d9829311fa191c2a1873b17222e2c44c82dd08e630643888c3311ee188c31482078e4224046378c810c6e196c196864f0f6e341c67b8593015e1b84050852b0baa2dac5b686f5040604d432c8c90830f0a2c40940e791b6058c01288e111c623940c38453040e00cc11384ed11a6239c47188e50066114c0b188ef03be13344a982d306f21e743de80e70b95081e46b857083a72dac5b6820704060dda0c3c8db02c62e0c69d802511c223b447587bb03a6020c3218c11004a2bc43da809511fe2cfc5a687b311fa1cec5c7889908e62d5c5a48b5f0bfe181444b8617030d074e6088af10f6a02542ff88ff167e2d343028b83112e185c69d8b5714ca0bfc3d988fd0e762d245c78b5f113211cc0c3cc9d11ca343c4738c250aa630c43128c4711ee18a449a89010e420b745c5841311090096012858a830b0d6c67b409387060a7c1b2402591da237c23788e3004a239c47788e5053e13ec1c1836511ae15c2040c1e903ce09b43b180ac807b01ac2b5402591b623940498453004a23bc46f8b3f18ea239c2b888d714ce03d401987b305a623f432e8b49010215c446b88db11de00f426f88dc8103020426f88dc8103317c47288e70aa6309464e8d3b1706152460888ed15e21ed404a88ff169a17fc6878a7b0b0a074c5498a910b7216cc23e85cb193a152467788ed1a1e1c1c42884c50c7221b401c85d319be138414a403d91de236c472809308a6239c2b888d700660b4c32e88e3044e299c64e80251a762e0c46f854919de23b459f8d0f14f616142e588510e1208ec3e9863910da24841f48959007204ac16b8cdf030e19fc0c2803d06f2020426688a512c60d543f341d398222bc43da80950bfe23fc5a686051706225c30b8c2511ca239c2a986270a822e3c44c84731862311c47b86291a76236c149853b16ea2e2c16e8721120231bc64086370cb620d41b3836b10261b84050852b0baa317c6348c7d19220d341a381d3160a11da049c02501250a960ae8033044e250410e409391be23b447587bb007208cc2c28851107d00e631c881a8057341c3db402591de238c01c88db012600940b1802b11cd028660888e511ce30942a986e4805723940f381e9054a0c3c229802b04da1d8c1aa402591de238c01c88db060e058c04988e711ca114c0f381e907da009418a83b306a900960f3826d01420092183c8df0a9200e43218c1115e21ed404a85ff11fe2cfc5a686051706225c30b88ef11c6077c5aa8b6316f22e3c44c847311be1ecc47e8b490da62e2c16e8c191866188c38888f70c5232744a48d3b11ca31d468788e7184a1c842a9890118de320431b865b106a0d9c1b588130dc217942eb852b0baa104c2a1422991ca00cc38483e911ce0b6c4a987e1015b0de41aa409391de238c01c894903ce07a44728c75015a08a415280930ae2235a114c8ed11d6138c46f8cdd167e33bc63a8228815b2e0c46f8b3f11de238c0ef8b551292079c0f48d3b11ca190c3d988fd16921b4c5c582dd015a0a9446f8b3f170634ec5aa86430f6623f45a486d317160b740568c1115e21ed404a85ff11fe2d3430288970c2e15245b18b79171e22642398c191866188c38888f70c52237c53d88eb19ba34ec4778b8311c6239459f88e707060d944b84229993a30445c1854915e21ed404a88ff169a23bc47181df16aa2d8c5bc8b8f113211cc4a48d3b0bfe181444b861711ca) (ReplayFast.packedGroup 6 0x136026833084af322c1a582568c2f220c11e88728197012c0654615924a174e5a486d28ad7239c612855312bd11d65aa856b11c10cbe2ab847485c70cbc171430798d20c1a29bc8df0cf618e42e985c08933236c3e481d50a6d05460a88181093102be64880ae8bff053405744f788f230c2231c4f708c509362ec84e483c7238426681e3049917c636184ae81bf14ec07340c38186037a1a8c6d50f210c6e18d83508bab0bfc2c7870d14c916e636989248b672a4c0ab8a908b5b047429345a9988e13522d0c8e302ba1e7a087ca93021e2a422b5c8df167e15244974521886214822b2cc0f03fd153621885208a87035c683453189ae247a295cc83192907fe29781ff184a175a090cd0302411486473802508d6237208fc8b10ebd004e009800f023d147e00b80130fad01060f380130081141637d80f90f4d0ce630a83388a07225c19c44ef8c2a185a223c8970c2d0cbe223832e8637111c18d44e791ee18a226bc8f718dd135647b8c6c85830b0447f4095812a23fa268cb91113112e659188fc896f134447688b909aa2382258c1db117d0ade34682b6891f22f447040f781e203da00ac0110029117e3d5864c82b70ed40ad40398f8200e2214c51f11d5109639c84b8825b04ac096414d8dc223a209dc13b02990b26164852a800b2a4c5488005020d0f9626b8d0085b3175c2f28c6a816330e461d80b105b2341a1e6c4b70a550096012858a86df245467f4365905234021acc1ef00a607d218cc12b0fd10c1e64186ea81cf039c323402591da009446d88e311ba05741838359044e0d94120831911c60904113815d0b1e0b7a18cc8ef115a1f3c18c887886cb009447083650eba237a1b2c8ed004a238445b88db11c60d64113830711ba05742ae836509f602744b3885903c214c42f7836f11da1f443b2438791d6214c36e84e486df1bfc340876486cb1e5c37f85ca86b3235c2b843198f621ea40f08504860f23b4012835911b60c64471822711ba0c1c120815d0b1e0b7a1acc8ef115a1f3c29f889111bd0c6646b8570860f23b401288e1060e1f3c34c88de860f236c47788dd060e0094472803311c6089c46f88e10aba23b445b88db11c605742c2858f10b20b7c3bb819d0bde04443b288510db223aa183c8d70ae10b765b58b6d0a26241a14ac7a510ae0a5216dc5e5187230ec05882d98e4e035a16bc4b10a750b4e62f818685932cfc25b42958d6615e2149c7970dfe1e4a145c52902410a0e14e835484af17d42d484f28487236c1e583d503170634486818a846b0a0c47e42298f6623f20ffcc451201024e27d809283b3164c38541ab91b6089c0b288d881cf039c5ba40df81be23e20a9c1530ec1059e390892c804b00944734121890a148c2238565065e117c1714025804a11ac46e403d825600f204dc68f09cd00962c58167024223b446d88e3013a089c0ff87cf11de13ec01281e104362372012c8df11da07fc3e788e30d1a048447784fb061e0764012816711b6089c04e88dd04361c340d582450b7e026c47341ff91b6059c47182270242027446f81ff03c208a446d88e309f623bc35088dc8453086c46e41ff91b6059c47182270242027401288ed11be081c46e815d04361c340d587b1048a23842df81ff11ce026e37f86bd01261e5c04d8081041723ac44e8682840f13ec205889111dd080e42986dd0bb21fd20ffc8ef11221be20e9c8db02ba082c397416791ae15c20b1c8ef061e1ef2090c0250f2e1bfc2e540e78a922d5a072c8530f76211a06bccff1a0211f421384250a4102ce08880ad113a23aa002c00502ad02b6088818f02561392041c8e3043a0b7c04c826c804b00942c5407796d62db41018816804b236c012808311ce2394229829f0be215c446b402580ee020c47687cf004a238447380ad11b6239422988df0066039c169894d079a1e7442885ca815b235c2b8408391da01dc04187cf11be236c47380b311ce020c05640b3929a0f34472829f11da1f3c119885110921a2c2f888d70ae102b647288e309f6024c46b85708107239446d8167006601dc47687cf11be08cc473820711ce236c0b388e5006601dc47687cf0466020c38488490d16256c2e5408391ce236c4718167044e2394019802511c223b44758077070e1f3c11980ad0632020c24b849b02c607fa056c8e3004a23840ef8a7b0c861ecc47e857114ce035c6088af10f6a02542ff88ff167e2d343028b83112e185c61288e511ce154c31380250e762e3c44c84731862311c47b862916ae2d245af88e311c2077c46d8167044e00cc47688eb00ee0e1c64e88df18ea08cc24b849b06aa02b41b78163024208cc476868b085223ac2718cdd19de317c6368c810c6e217c472879d0936239c24b835511c613a407281df044e23ac119836f0166058c277854d10a208ec46e84ff04820b7a090c2d105ae0b6c16c8055114a0ddc09087e081af304457887b5012a17fc47f8b3f169a18145c188970c2e309447288e70aa6189c01287b311fa1cec5c7889908e630c462388f70c522d5c5a48b5f11b6238c0b38227006601dc64e8cdd11c231d46878c5f18da320431b87f101ae2394471823306de058c10e824111b9035e16681d316ea2e2c16e87211202196c41a8229069a1fdc06b422991ce238c46d83770e86057446e4207929a0f3442888490d16))) (q (ReplayFast.packedGroup 6 0xa462e6871b0521195642888b489bb238c11384dc8c9b1ebc40e42db8bf223745828b0d05b511fe5a4873b16ca11fa323c8df0d5a240a22ac507119d063622a885b031918961c1805584fe01521cfc8a111d5039e17f85f9161a25545a5839f01ce237a30ec8551081186e46d81bf005a02b212bc257191117965ab83cc87cb0f9467f418b8316236a0e6c8e90e6a195a053cb17163223740e680a68bbb0784449865f11c1175e38180f7041d175630e861b0af5173633c871d052109d6202827507f901161c1803f008a0af436342e191c20504170430186160c022e3c5ef0b8d06c647586db03610c36186862486cb01d41b2457d85ea15f22c8c8eb10aa1eec2c845c18e3e18cc111459191d617744128516893b08dc35f428d893a0a322bec27305e10a3614681508a17142c472456d8a6602aa1a8c7bf06a1153634b88e48a6323943d2869311c905ae46f85db0b0205ac257445191d619d42c6857d08a11366267827f0f45071e0b984fd0875029e0e382128117029c04544cb91d621543e184e48117022c24044a790d623ea099c8e50f4a0392091c1230266147a0fdc1fb0f1107961098377007e0bca0d1c8e103ca06840d1838a88371bcc472424f8836093a16dc2db08eb14f44aa407391da13240394427898e23e2085c10b00b50a3647289990e6a036426c828c8533207c410829886d7131c142436591c2132c0a081ee82c311140b042db8a6a1cf425c401391da1324009425991da04e42038258854b0d9467f41ff807e0bec17540e591ca14e442d87030af502c632286a30161037e59f8b4901be237a06dc4a7134a102a058c97d0ad900ae5ba84d0804b00943c588e7004a08cc01580db0e62237423588ed0fd61642012c8dd004a11ac473402b91ba00ac23588e681030df442e402b91ba0dac47088ed0056238c46f808109f213ec2a68d0f0e661ca439a8d3b18ea02c407288e1005623b446f88e306d6020427c84fb0a9a1cd4058842681cb23946078b8311b61c5c57889470a6a25544708b550f6a02545a78b6308fe257446f8b3f16921b4c492847918321c440058605067230cc31184e7082611d40ff82da816300e4428883e810323b404088eb11be23840158039004a237439a885111ce119441f40818102235c2b84081804a1ca463a87331a7614c46878b8311b6237438b8af106d6251c29a895511c22d543da8095169e2d8c23f895d11be2cfc5a486d3124a11e40058605067223b401588e302ba239c6128919054a30c404088e5181e188c3c18c9d01ca30642738cdf0162104c23a452180361482298c8dd08ca239a290c019003a1aa2218cc4709cd0dae477873300490536460854911bd02c667788ed03fe175c26b8c810c6e196c3f8883506d6164c4098cf7029a19542f280b10f6d009606d8024840723bc1d484c907dd02a646f85cd0b8100ae05488e50f2e1bfc607802b0862343c5c188e311b6237438b8b5511c22bc43da80950016237c59f85490a422d3430487290e6a1ccc5b1844718ea23bc69d8b79160a13ec4a3895d161a104c23989550c8e11d44928c1b0e2230cc0ff862309ce080c16dc4d71902196c31b8c9d106a0d9c4758cdf0b261dec6718813029a239c23588ed19de14c461285d705b502a601588e30a421ccc47784fb1706238446f854916aa2bc43da8095167e2d345b18b7912ba236c46e8717005614845828b0d12aa2d24369892508f21ccc4778947082611d460d87110016182419c8c330c46139c2188427015211ac47340a9993a1ccc69d872918ea343c4768cef09c61eec473856b0e46135c0508c81029a18dc32d80a8884f2374213846b11cd109e66f88eb193a2e0c47088df0a922d5457887b5012a2cfc5a68b6316f2257446d88dd0e2e2c14586895516921b4c49284790a421ccc4778947082611d460d87110016182419c8c330c46139c69d872918ea10c4687856b1706237c59f88db0e2e2bc43da8b05161a25545a486d3124a23842a48b55012a2d345b18b7912ba11e46128c310f0633bc47684d70a62320467f8d010c6e196c41784270fe220d409a85930ef6338c4098c9118fa317c63445c18a922302015c8dd005611ac473420390a61b74364857b024e14320aac1bb0fd100ae5c188db11ba1c5c57885d50a6a25544708b550f6a02545a78b6308fe257432684130c8e249423c847518361c440058605067230cc31184e701b6343c476802b0c9a1e3c32c402b82aa23ac66f802b0f1e3272040c8e312ce1af4040402b981e07fc26b872918ea320431b865b065a33bc47687331a7620d42c9836b19ee204c32a802b0e5231d467f8d01105e109c09a8c9118fa317c634415591ca1bfc46f89990f76227434e88530dba15ec09380d90c72055410188230cea1b0c2a785c08cb323b45c188db11ba1c5c57885d50a6a25544708b550f6a02545a78b6308fe257432684130c8e249423c847518361c440058605067230cc31184e70e6634ec3948c7501b6343c64e86590f7615ac26b8c810c6e196c41a836706d6204c0a680a10dfe1b2232cc73311de237447588e7054a235c2b842a59232236c22988e303560a940f483ed0101193606d88dd004a11ac473464391c6027438642a591b60a9447145d591c604742ea824714f518a64a588da87eb20dc2bd408187ea0202312c2af06a9) (q (ReplayFast.packedGroup 6 0x11dc0a641d999be18c43f887f303b105360a685e48ac3213c2b046238d160aa2058c6070161143e264850e8c230c3c0af43cd919223ba1b2c8c1079a221c1b2460f91de09c41d745018d4a0542118c375046214021e8c46b054d09ee476827b07a117ae2f385e90d590d86150817300f107e603a836103f105f647287a502f9175e61288e70452189c48484728b9f09a410942a791ce0e0c15345a1907a23922b5c2ff14ca04740368a7a8ac711fc4ae41558dba1e5c307815080cf236c0338154806323ac6448c8b069a1f243e580030061110622088dc887710ec46d452791ba1a8c4704011802e004447783b907010e265ab8b5e846b16143cd86548453188c6128c3081db03b453382ff0452104c1c440ed846a15bc2a240eb85fe149a036c0ed00da03aa2a2c8e31706173c4924531961a25521c4c8df167e037c492838903be2e02038c07111c10dc6473802100460dc2291c737061e172a28dc1df0b411466456872d1115142e2b188ea82fb239429c817c802723b42358012866f2d8c5bc405380a6016419b45078c6618421b8c38306e100c646d834d068e142433380310fd20624095893c850f1f3414343ad875a2382276c8eb111a0e7a0a9c15311dd110609b81bb036910ee01881bf03110d8e1b188ee871b309423c8c310c461e0c23d84d5190218dc3f8864f192a20d42c98cf71a0e14a4242831b1266148c6818cf519c6204c648838d18f90fd6346842b11a900ee119803a871b30641c643b78dfe214c32b439984661ad21c6c56b18d10dc6473829f0bd50d963c3800486ab1e1c2a285e286a7142c11142ed88821d6a03cc44108ca10ea033c07900ce06d2140c8ed0ce20f4c376427d91c20504176426784660baa016c2130cce00b4276425386ca23820d7c6ff0719069613e88ec833f0d4c32e85ca83071d8c106837902df099c1aa415f89920e620a9c4c9076d04ce39988e510f223940a986450c96192444785e10e661b743e187f503c218f4470815f0266235c46e86450c961924381863d11c207842de838c82bf239436e813311ae1c0c47187c3070e182c28385d711ba0a04120821d02de16f44628819096e200411988ed0812057a0b7c8e510f1057e0a0848082a7239437f88e50f2e223c39988e50a62163c0af86dd0bc21f0c3fa869d07ea106c0c1819f02de088c2a78152833f1b7444785e10f861fd439986650556235c0d78253033e06941b8829284a7146c39241af911e094c36e85e10f861fd40c187330cca153c1118833035e23ec44787c30bc21b743fa81830a32088a0afc7c31116102c45581eb11c21b240af884b0d2e21ec46e4665835e1d8433281b9034a0e72341c8eb0f7603ba340c683120a1dda2ccc5db0b3115a62a785688c1b1f44306455b91de12dc45b84ad03be2382199c55b0ef21dc20dbc09900520cca0dac8dd036a24640db464d8d020a2432687070cad1a063e887051091193614484c5108d184638f8715014d0dae278836a8ba71c14383891c8b9f077c46f8b3f0ba516c639482928b37079c2cd438991c22d542a485ce83230e242d84129837604a40c8457399de1ffc678417f91d6178442a817e8843238c3d7842086c722b41b1898d0ae5087e2c7869b043d02de53380b714c9109e25f84268553236c09481bb0315042608482a88583046408b85b2851f0b0458b80950f6a2bc45778945163103ce079828e8667004432640e78666039a0b5c16b11b5142e28588da823f1cfc08f457d8da623aa26cc46b09b1048e2be88e6816302c4471400f801e048a0b0c2a102c107fe0ff88e68c1f1bc4475460d8e561a022d8c78111d1147e007851e84c70a741314063862e07a404b80628aff0ad42bf4041801e0102282c0f10a090d8e42688ee803b007400c80a6803f008c00f80a686c30aac448863d0b610d761ae88e5053e239a05ec8ed04ee120405e833c86bb1b6436288dd06c20d741b187090c22183430886d911ba0d841b187090f9e162c47188930ed60574353460d91de231c26688eb09561eec429868f0dd6195c473860d0c1e0a7c37046eb91c61dac44946e191d6214c3dd88e90f2e036436e839f104a0542308c6d90d8a23741b0835d06c61c2447684cf02821b8437586f311c6184446e86c511da133c0a086e10e120d8c1ae83610db21bac1c688eb0fde239a379c70902ea0e3447587ef11cd1bae26788ef094a231c34688eb10a62104308887a8dc30d8436c88dd06c6162c44946d98db20ad447346d98db20abc47341d991d6337c0ec46d983b6162c47146c58566239a334c66911b517ae1bb82ee8ba306d401d889a85df239c177891905e1114642a845081b7036c4774169828e05a2084c2b311cd040e362810902061012147c5eb0ba100ee0da803b051d195e32b88428cb3239c23580470cb221c2222c8db088a18a2369c5e1111e1632131c27b04c50316477830f01890aa6473838305511afe43287568d7721fc1f946b391de18f4457839a84eb23b413a821281cf039c49246ad9926204a351c137036a01fc0fb46a18fea0a0420484668d2f13e4471858a8d2704dc0f7468391c21aec3bb465f825e04b2145ccef19ca33d421c8d09051505a60a7816904450a1e4738233050e0b9c32cc95705d1116e47286dd11ca214c22d43f187e2195e4d188408b9b23bc264866d0951) (ReplayFast.packedGroup 6 0x95669c82548ceb34ec2f945039a7609520a5c14b11c9014e02988e080bb0174477402d805a236a094c15d0251109621288de823f18f408f432f865e2382268c4d111bd13be33a88ee82672154099437186e2239a102c20511c10d46147850282cb05941a841b7801a06da1d3c6a711cd0a3e17f83a6830f15940c3414b90b6052a0eccd3b11c215245aa850f0c12146c32284ef0c4e11ec0ec85a911660a3c59f8b4884eb23b4235827484bb09744aa456f8d4a1a1213dc8ed077209ea0b5c41707f1053e0a3814f02d6088a147c8e116aa15242b7415591ca1c040aa88e880db0e3c023806c8017002c3028b3f051d140609f8144839b239447581cd11d21b7444e879710a6143412685008417082c47246a9967e0b5a23acb3f02990a9e1538b0d08ea14b435a86b08cb706dc0c1452f84720e2c43b885083f707ec1bb44d98e3e18cc297440598ea196a176c3dd078e1722060c8db11ca114c17a82a900660bb41bb86a901820b2a15cc40509b1014e037805303e101f6476813900fa0fe2065c3ed0572032a026c0450099196e32d84c31901135e63a86351902317c31b44c38986135a365c50705ad17964608a7b0bc90bb61bb82ed04250dc61398370875723b40b887af0756069218cc8eb11b61f5433383190b191b2647683a907ed19f647880ac8253089c01981288047008c01084e6803703ec07f85f88033006400d84e688eb11d417f455f8abe2392297c881014d0f4660785650a5e135a026c8e711da132418783d10706004c13f804d03b90cbe33e832e8d8b20d40cccd3b0d9503d60cc80f486cb299c07588d7126e0d9235bc8f307f50f461e888e68d13236c577871f0bc9109634485db0a29017602e804085af0b5c212418d831a0f9a1a4cb0d0691158e5ab85628d6b0e9c29e893888a323ac3dd84508d632d7c1aa46ad929e249a13ac25904e9047e447811e8d4f13dc26a4355913e0d5421244d196ae1344470469b927216e231bcc190cc9158e49c8636899f23b426785628ceb13241d485c88ccb11cc2cf44d1967e1adc332402b96ae2d7c470802b09a20d54339cb3f126d19962128355113d0936475889d0e6a0364286824c8cb3239c13f838f0cb1197633a87f48c8f1ccc445438991be2cfc31e8b49071113562d4877f09a918de5af84248c1b306c612877d185a31a426b8c830c6e0cb464a8c970a8e31d463e435391da0ea426d42ed837e00fc02d417d91b605f41a94079876201e2156c8e106ee08143c44177855a05dc176448198d231ac3728c610f2e30421fcc8ed090225941fc457590d615d2303c67311dd015626480548bf321cc472855311cd139e44188e686db130c273420791ca084c1bb836d040d17962d689368b3f1354261cc2518590e960db820c85eb239417a85e4859b23943c482cc840b01bc261820503e5071e1598465038d041608283a4818b23bc26680c485ef0e441c1879285e3239c17b837d05e114fe36a87648a6b07840ef83af11bd12e63ce836d0b950bfe17f84b9160a03aa212cb3f084a237a27ec937160a16b2212c89f0a6a15245ab893685b30b6463e4207805e0b2a058c20709fa237c0584207840e237a1a4c9550a7a0472103c59f0c0e238c27d86030c161f3c1038875131a1bf440c88e90f9e0d2421288090a7d081e2cf860711c6180c30587cf040e23a22cfc7cf0d2d166e1198465108d0d1643086f6867f199c19f834510b9160e28d873a8abf1b743cb859e8aa3237c2a8889d0c8d14e647285390f42157a193c269127d0c7618e832707dd15be5af802a8ac71974476411d823a12e458285ac8ab718042b1453b8a1e146c30286450d3509f613e88ec84bb19c412e44d59892135226bcc4909ad139e62484e688f3311c26b447388f230ca114c473045113465bb84d08a6b2ddc492428f851e2d32005c28f0015025604a8b4c8a3702545a7450f812a002a281c78d0a750e9e3c68b4a85ff0bfc29a42a785fe17e208ec11d0a6900b60ae802c854324ec47382a7027e0772033c06711b901e6150807885db0e9c176418387da060a23bc50f11d911be399846e8827146c471416f853a05ba1a8c3b50b350a8e456855a843f078410f41b7854606da079c0f901e5032606488d6816302c447142db8d6223ba161c6fd0c1907563958350801f05b400740df8bc20b0a021cb05051e162c5c181d50b16037c5c18b05051e010c53d811d05b615bc5a7850312ba2cfc23f41d583aa140c4ae8645167e2d32021c8e311ba09040b98b83160a0a3c23b80910a062cfc4ae8b4d08fe0b6c47382a10085037e582828f0ae2299c17f82db0ade037c353856b1822160c303869681bf104c332833901be1342103c349040d1a9e582828f0ae2299c17f82db169e15bc5c1850312ba2cfc23f46a3961a0d544aa45638c0a158a34dc95d0a05158e2b185028d2f216c37f88408ce304742fc4665969e2d2c2a0465d82821fba322c8e116aa152419b4355842a007431983548bcb09a41f4456f80162d3c302412988a604a22b5c56f0bf202540058b3f169a181427782db08fd010e473811d14f62374023838f0ad6010a2b7cb3f0c020bfc5338b05051e2d3430284470ade2e0a23bc00b0c0a2cfc5a641d596aa238400586090c0a15245a08b4c83a3214442541cf83aa073c0e88342811b023404582c6829b))))) (q (q (q (ReplayFast.packedGroup 6 0x16c43cb8c750b961cc461285d708f6052464581350e9614dc3b241498c5e1fc437088350b2e0e9c2dc8b4901b215c453340d985fe1c0c12e405d8f8e1f143b2404d91d223842c2802911da13242c588e3002223ac3de8203096612d427c84fb09e2239c23586c902060f2c1e980150dfe1e5c3b787310b950056476846b0d92100426483a904b2004c4728263074a018c13a8377007e1abc017805b039221ba008c8e90b0a00a447684c90b16238c2f0889d10aa004427c80d9002a1bcc47640159216155428b80ef11ca0a2430983f304d611b4384823b0c72239c0ff8595002a050c02683a48023215444e85e10b16238c008805d0f7a054c27f85550a2e05fc1f9821b051218e40b440d984fe239a026c04d07f103461248284817f1624138404d80c6105a014c04d00521f6c3ee87648053162c471802911d6239c07988e50dfe23a43cb8523184a162c47688e7005223ac1d4827f08d6130436484010ce2238c079894911ca1bfc47480d101b232743cb858510b61324039804d03d2079c2e4868f07a60f2c2e58731051202fc15b8462817f343c0a4858f017d05260f081df11c2170c62f88e50f2e216c607894900d6089c0a8822d02fa052c577872908ba185c53382ff18ea076206cc8e303d2079c4a484c9013a0c3c1c181dd0d2211a41b440d191c6077c59f80950c8a23842a48b550c022e0c4ae8339181e08a447588ed18be11ec472879710b611ac3648409075213240a2814300e6337c0f481e703c205cc0ae81710f5e064c6878aef06f217341408b05162e1a3c15785310a8a18dc61280d10cf61d542cc86210af61d342e540d191da112c678861708320362067c43d087e0dec1b4404d805223ac2c588e303be23840f088e90b0a01344c486030512214447380f311ca1e5c28286d10baa052420d857b02f6187c2f8404d8b16238c0ef88e111d21614476802911d60ea40f381e10992239c235827f028a01cc36481430746214407988e50f2e033c399889101a201342e540cf91d2162c47181df11c2161447381e111da00a447583a9099205140a183a310a203cc472885b019e238c472885b0b0a07840a183a310a21daa067c0cf0d1e122c2e181330b1e02fa067c02911d623b42c588e3129223a42c288e703c20ea4264814502860e8c42880f311ca1e5c29184ee817f12d4476846b0d9210041d4827f098213240a288e30d220b7c12481a9093a0df41748303060a02fc06182750a72033c19e413391ca1e5c42d806b044e08b40a5828c81e707a40f3865a81b318c44718949193a1fc432786750636140c2948d07118620d42958c690ae2253c5338c2d05fe151460c40298052182c06c85850a19036601486030c1621542f088ed099223a42c2889d01b20a2442885550daa03dc1d486a0805300a43e287c70ec900a62c588e311d207a40f388ed00520ee406f88e5074a239a014c1e10b16238c0ef88e111d2227401488550bc223b426488e708d609fc1fb8867081215543b2402990aa162c47181e903ce23a401484a3094204cc3e1857d11ce05bc1d2402991d222742c585850bc200a43e287c70ec900a60f088e303be23842e1855110aa07a40f3894911da13241a285170fea23941a986db0daa053c0bb840707ae100420184ef062a0de427f87af010608bc014820f01e6088c001821300ae0dcc1ba849c82ef23b41d4894903c21324376826d045e05dc107884707f616520a7c06b044e053a338c7b50ce21c0e57784df14f514f629e82fe82d301ac113816888bb322c270874b0ea9037e34683a901be23aa125c7950495093e22e81c5838a093a37bc0a50ec9046e47085ed0236078434045b189f61eac2d845ef91c2163c3b288590bde1dda36bc8e309f6259a357c6f711c90e5e6088637072d1a8e5ab85830d460cda355c17302ea195a34ac6b90d8223ea2aac8eb0f8a15520a8c8e511b6216c36b806b045a088c0a8814b0da20a22158c2b10d2916060a18680897b23b425e85c901ba119a2bcc5890fc50fee0a1823307f51586471816d03ce087228cc7990d5e15e2253c85b0dfe0fc20a3c8db0bc21eec0a388470ac21aac35784a6872722443e788750a310b9646d82e50d560e4c2c0470190c6121237ecc6b0de9082627b8c1909ae30b43f8894f0c9e101410442d991820b6440a467b8cf6243a379c3a909520f5c23343f390a2184a0d3c1a1034e0fca320c835102a19040c2864f0de51ac666f86b08df7317c3278c690cea14ac35a448599be121447546e199be23ac4768cf108961b821cbc9130df507b60f685af072d121635287410a52140c24282e28a7b14f429846fb98d21bd2369c6750da51bd631a8c7d0fe21a1437a46f9801e0e9237bc02f05f60b1a12ec11d0a7a097237ac64f106a24aa358cce30d611b1631785970fe21b12379c6750de3341c369c6d306351bae6348650841319d441a820906351b862c9892a8db3341c17186d38a52140a35ac6b505c5082610485028d6b229c28146b199be23ac35287410a52140c18d8485890a194c2c9844b19dd194631a8c7d0fe2182432788350be6230c1718d070a5209521a7cc91069d0d6e1ad86508d4f0d6c67c45938b261942352c59319f11a166418c968c6b320431a46099902325a287c50f0c11180630086088c0b143c30245f39a7217ca2fbcd390bed) (q (ReplayFast.packedGroup 6 0x22cc2dc88c118321df41e8836d080a18d41968199106a32740b184c7097e1fb437285fe803323a44708585002e23943cb8011014a040c36880e514ce1f441618c7510a2162c338854916aa143c5c18c0f088e1cc4367800111ce03246128d0f11c613842d9822301b2155c2a7851b0236026c3228cdf0742257406f83b50bae22cc67784ff160a086c59f8227045608945a48aef0b7203ac60c836d185a18bc0848597065a006464e8163098e12fc3f6894f18be337c6348c7d015e1ac4461834f0ca6179c33a86e50636230428189370a5200742a140178b1e00444748103002e024466f811708fa1c7c2c58b830ce2239c06488e3036e2cfc04a864512ba01046778093193a23843e88731014a161442886cf0d863094687821b00d6317c33d814b0b16238c47085ed0fa21cc4052858510a2012c3d5855d116e03bc37485b702ea1dc42d386b90372052432b414b98ea052c1d385b916922c14298414b8b1619c404a864511c215245aa850f1706257419c85d708f6238c10d822700d61c7c3628635068e1fc432786750636140c2948d07118620d43048c7d18d2052c57788e10a922d542c586711706238c582804d169216e43be88c1126e1a240758a7b14ce091c12d81588297244c2dc8b49160a14c20a4c7730dc502462ed81170fa2227442a86d50cb9005e2c5867111ce032447181b7167e025432288e10a922d542878b8312ba0ce42eb804119de024c64e801111d2040c3e88731014a161442886cf0002309468784e10446155c08d8cdf026631d40a48091012e13fc53d87630742317c23d801707aa049467f8aef0d8a047430a83a68293162c5c1867111ce03244718b3f012a19144ae8c250436089c62f8aef02920e9c2dc8b4905fe15c453341498b1619c447380c911c606dc59f80950c8a23842a48b550a1e2e0c4ae83390bae317c23d801111d2040c3e88731014a161442886cf044604cc63a85570236337c270804119de024c64e80f10096343c3628cff1a020a94415865510321e543cc83950ff21ff434a83ac82671cc43d588b70dd20cca08dc7d10e622384052858510a2162c47185e1113a215436a80f70fea20043fd880500521a02084cc5f0b3d006666f86c50b2e035c41a801d00321ac449b894f05b103be470855d116e046a00bc58b11c6060c2b0823704921d8c1d084b509661e2462f816d002e2e0c33880950c8a25740498c9d008233bc470851f01de06a40ca88b7160a2c5c63a8531169216e41d386c501ae121c017810a8207238400880a50ec903be2c588e303061ebc2c0851e8193238447480110b16238c0f380f301a20324077800109fd03be472879710b6238c0f481e111c202942c288510192000439887d10da2141436687af0af61b0c07788e50f2e23842df885900d612bc2ea8847101a20242e240ef844617b433d806b0c3e0864404884681a323943cb885b014a1614428869f0ded032647080a50ec9030e35c85b480831324235827f07520e04020813f119a12b2011c6710692146c3028b83088e238c0ef88891a1e090426e8b3f15de11fc5a485ad12ba08a4459847b0c5e1fc4327867505c6140c2948d07118620d42cb85a909aa008c365406d8a062d2429485b91a0e244c18388c280d311c4068404d869214c453d80a7048e01b2025c6c10f5a15d2014c17308a9005621c8524802300544738013002223a401488ed0b16238c120856704f6125c27f804d08410056473801311d20044448802911da162c47188e10c7a161400a868d07520ee424b88eb02fe03bc27f85e110aa1b5410d8289029d00564708011002a012c3ed87dd0ec9012e00888e90e66162c47184fb10f223942c28579093613a427884f911ce23b42648145028618f444883a310a2067c2e5879b0096052a00ac8e711da13240a2814308d60fdc47488e10b0a004431e827f0026224439980290b16238c06880690f861f6c43e87dd04e223ac14485c510a208bc260837902be12d41e583d30206005443c809f012604cc10d406991c2239c47684c9028a050c47480110c7a224439980290b16238c1d1806902e608740d4810910f223941b088eb0a7e03ba034c8e911c2161447388ed099205140a180110c7a0e8c42888910296343c47488e10b0a239c47684c9028a050c008863d0746214434c846b07ee01cc13f8013005233c41a984c10812041c06185e110aa187430580688187337c2c78c5f0802112c63a858b11c6132423580d10ce22d5447085490a1e1ccc5c1821b044e08ac11286df167e2bbc1a1837d012a19144ae83390192100413f846b09920c3c3b380450c22030c17440c9993a21e42e588e518221e6c32c838d14ce0522025c1b711da11ac1fb827f0026132426084010206060c04b806304ea00bc06680c90dbe012c1be8330829723ac07786d50c25052653d8351113d01360a084c904a60c5c0fc8060802323a401488ed0b16238c02682410282239c2b3801304f6133c1de80df11d623940db83a506f20044129405d8a0a1dba026c8e90b16238c0268317062a239c00983a511ca1bfc3cb8522809b162c3388b5511c2152428788e918be00a447684c91706238c026868d094a0fbc27c84fb09e213a43478d0f193a01744758cdf06a612cc59f80950c8a257419c88e708d601cc1fb810702060f2c1e980150dfe) (ReplayFast.packedGroup 6 0xe2c10d80b9018e04dc0c98377058e016c2e74017802e239437f801711ca216c00880a50b16238c00481df1112090447486ab043a13ec0644017802202942c588e30012077c4448d0f048223a43388b8308de16140258851002e03fc07d81010006006c31986f70b6603c400087d1003220644758cdf11ce30941198869018a06dc1b58b05193a195445d8235167e14c43ca87991822299c04a855b169211fc313895d116610c401484e901a2027c04883910f5601e463a816d02b604f43178aef07321fc40758a7b18be0b5c0a685a9122602842408597007b17a441a87008053133447181df048215841bc87bc802f162c0048011014a23a42c28851009611bc47181df1112343c12086711706005c27d84f109d2006464e80c911d6337c608856b11ce30942a98627167e025404d80f100021cc43e886cf0caa08d440c87950f32299c434804100522c1429e8b4908fe25744598431011e002447480110b16012c052858510a2005c47184fb013603c432a879903be22243e8881910d21cc436786c30aae01b400c88eb11ce153c12f866b026613c42748795008208d45338cdf019232742378241018605b41da866f007a087a061c011160a162c47180090482163c26e8aef01d631d416088e70aa630442b58c250c4e2e0c59f8671012a14f423f895d116610c443481b703be222468784cd11d20de40c1807518be0cd43c2854b0b4a16bc53d85a306a215cc1aa8396811f170411185ed01220e443d5807918ea05b40ad813d036a2bbc31680eb18be166416b808e812330946088b830ce2025429e847f12ba22cc5a4873119be327447181df1112343c120858f09ba2bbc07582d71226306423c86310fe2024463a8405106a1214671881518fa317c634408f8ae60e5a03ccc7511ce154c608856b184a189c5c18b3f0ce2025429e847f12ba22cc2188b4911c606dc0ef88891a1e13341208379030613fc03a84dd18be0fac0478aef19de141c075807881370044052876480f30b5c1cb406d912a16bc2b487510e92172a00bc58b0012004405288e908de238c0ef84cd048208742b0817106f212ac3de868f11d61a0c36a8764801323a400888e1002e11bc00440178022238405288e911d6178444e88550aaa1d92004c58b11c2004405288e911c6239c00b817309f201e42c288e50f2e002403680f10ca901b600888e1014a1d92004c3b111c613e40b9809d061e0acc0e3869111ea033c26382490011005e473801111c20294474858b0ce22e0c4718d0f184a005c27d84f109d232742c2804b10a2006466f80c911ca30442a980c30ad603fc07d8101000618cc37b86270b6603c439887d1046a195440c8a670f2a1e64119886901b22c1428d806d0c8a25744598431013e034431887f10136239466f8597106a1214671881518fa164c33a82e30a0614a468388c319de196462f8a7b18d214b434d89128187162c471801709f6004447080a511d21614428804b018633bc06f80f10e621f44367865510321b0c3ca879910d215cc408880f101616ac3a787530b461a5447d83ad044618ac2cc40df80222384052876481a31f2412b844905f2071204fccff1a020f942118007013d0326253860b1175030e47385530b16238c00888e9002e13ec4708585014a214400c8cdf0096327427484f1184a343c3388b83018603c439887d1046a195445d881914ce1e543cc8c1110d201042b58029160a189c29e851b0c8a2574459843100da18c43f8864f0cea0b8c28185291a0e230c41a809b0b2d030e00888e1014a1d9204dcc750f5602462ae88b70f221ba43a7877080db30442a98c250a3619144ae88b308f2244c2dc8b3f1691010667f8d0108fa035c1f2882b007e0bec01780070d7207b40858486805319e428884e10a12095c279839d007e0bec01781cb0c56030c086805a80331eec2f0889d10aa184c36a87f510321cc43fd85aa802f343c47388e111d2004406480170c661bdc068806d0b1619c447380c911c6004447488e1002e03440db8b3f012a19142a48b550a1e2e0c4ae83390bae01046778093193a161437b87d10e62000408080ff0b6618cc00d80a510a2309468784e30bc2227442a85510daa03dc0ea87f514ce2c1463a87fb01b200a45a4821d0b72091c27b8a7b086214b449b88c118361df420284c3106a18d41b3864f0cea0c6c28185291a0e061404880970df20062048cb83042e317c5778c690bf617aa036ccdf0b1e162c33888e3036e2cfc04a864511c215245aa850f1706257419c85d7008233bc0498c9d020203fc2d9800301f6309410d822b044a317c23d806d1912322c2fa87c90696003c1bc87bd098e0244213406d80da238c112822b036e33fc680841d0aee108c03181830ac2092424e886f0f12026a036c06d012a19144ae83a70b722d24582853080db18c436287f118ea193c2b882c30cea299c18d80d900d9027e3c4841d0aee121c437809b86820df408240918f12113c1274019826a0b4a00bc8e70192004447080a511d216144288d0f0b16238c08187d1002e239442d879705861b4428280e50af6299c00c81170e3e024423e8cdf013617b44078807108a18642cc409b99de027c63a858b0ce223842a48b550a1e2e0c6078447184a238c10d8b3f044e08ac112809515de191458282ff01d625745a489370bae))) (q (ReplayFast.packedGroup 6 0x24c64e8553184a30442b58627036e077c4448d0f099a09043388b8307160d640fb81ef091e0e944a88a7b04f233bc1a4858312ba22cc218802911ce238c5c1817502ba166c57781ff0b5a0074473855316ae007c3c382010ac62cfc0fd8913126e0bbc23c88c10656028463a86fc803b0ddc00e8922805306d4042807f055a0bbc18f892300761614326401d86420bba00dc011001e23ac42a88e90f76178428b881f0b16238c00481df11122c1428c889d09c6337400388e7012632742a98c250dfe30442b586270e0e1c1400b8d0f099a09043388b83043a05d40ae845510d615cc3fc87fb003600442c58009001e23ac47181df11121eec120821d08aa21ac00388e7036e15841bc815d02ea215447485e10a2e208428c889d0e12005c26681370342099c17e8377047a018c037845105320e940f8814708be092c48b401b803a1ccc00d401d95de07bc247807b14f62cfc08e85ad0b062d2401584d1116610c410487ab0e520b943b8401b90ea1d7a007c58b11c6001c00486ff0e0a1c2400b8011003a13c4007823b0ec9003e47188e7036e13340ef824106f2060c04b806300c201d41c5800f026e1afc1bb82f5042600fc01781ff059603d400d401d8b16238c003800911ce06dc3838705002e077c12080110ac200a40c187cf10ea14ba00dc0bb00b5003e47388e303be222426682410472025c0318075071619340f8813704660ddc0ff82eb0426068c139826901c20bd434882f1089d001e2c588e30012077c444824111d2004403c858b11c600240ef888911d20044047801111d2162c471800903be222400d84fb11ce154c6128091182215ac31384e909e2005c5ab8d0f099a09043388b83167e025400787cf0e66125c40c85cb046621ac43487950f361e645828a6705ba1a8c29e895d169222cc5af8431113e244c23c800702da056c09e8aef06b200ec07580d106de161400c8cdf057233bc62f87330b963274634804100d9001e00888e90b16238c00481df1112006c27d8c25012230445c1867111ce2cfc04a8017001e1f3c40c8b050d46257445985530e66172c3ca886b10d21e6416e8b570f36299c29e8b4916be227c48984790ad6189c218849b092e05bc44881b7193a13a42788d0f099a09040c184ff096208e4129806300ea0e2c62f84dd0556006467781f1026e31a45778cdf01d6010434288351186001c3e480030a2213841ce8424800f18c440a803d0fe233fc680841d06de0f943298423021e007401f800705160d5c24380fd14f5023e4758585003101e6472885b0d56087427d809080db14ac035c0af0079010663e8c750f56162439987cf18fa17a463a80a1115a0e4c374879111821b3c3a789370ee215642e0403d9186341c2948631102a1fc4671835b19ea0482007c58b0012004447488e303be222400d84fb11ce2cfc04881b7002e13341208c5f013600f40018633001e0dbc1a6821506b204f405c400f807a040407f85b30c66000c2c588e3002223a400481df1112005c00d84fb11ce06dc04d8cdf18be154c6128091182215ac313847b167e32745ab82410ce22e0c020823b02b604f400781e315de07dc09a8a7b023a160c4ae88b30b5218c43f88c9d0b0a16240528655098a2db428988190d0e21ac43483948083238c0ef88e7036e317c120818300c60e2c09b8135042609cc4718241012e1374577823903be222427d88e70aa630940488c110ad6189c23d8b571a1e19c45c185890ae21314533881905fe0a1c2c18b0514f6257416480e711661df430683a700f100f62c588e3002223a400481df1112005c00d84fb11ce06dc04d8c5f167e02442668241007a33fc68080d7105a20bc00e85e309c202e40b683b50cde0f3c1ea83d909521abc3ce8522807b0044474858b11c600240ef8889003613ec2c28589098a01044738553184a19c459f8095170615c453382410b1e137457782ff0ab6189c00b8b5716922d7c58280eb06aa160c4ae84f70862006466f81b7193a343c047801111d2162c471800903be222400d84fb184a2e0c00b8b5711ce2cfc2b88a670482163c26e8aef05fe2d245af85850b12131440c8b0501d60d54338858312ba13dc2a98041122611e404a855b0c4e10c4434886b0032337c0db8c9d1a1e13343ca879905ba00f42c588e3036e13ec64e81df1112343c2668241022e04642a784e10c621fc403c81830ec605b409e866f05be0dfc0f7812b00d601ec0368514807b00f44898c2509ee238c27d8c9d16ae077c4448d0f04822e0c129806319de136462f8397126e31d446085470c1a01e201ec18302da04f40f1803b06b229ec62f850909b20d94634852b0142183401e408f8b961954394823b18ea060c1298cef011d02e666f8c9d11ce154c6128c110ad6189c23d8b8316ae19c404a833712ba22cc2d486310fe2238c0db8183012e137457780a599be343c2b88a6705fe2d245828b5f01d6227c49b8913118231a4050852b0079026e26681df04821eec42a801910321aac11c82330a4e060c3b1813d0cde00ec1ac81ef07c20f8c1ed821306ee0c743ec40918192180c253408f98be0e5a03cc4fb193a077c120825319de1bea020c0c901f21dba00dc58b0012005c47181df048223a4008821d0ac205c41bc86ab10aa216c35f88eb00521ccc25c88e70306025c03181a300c2) (q (ReplayFast.packedGroup 6 0x5c33e8685037620d40188631102a1fc41ad8ce30cea1a9c378401b8b16238c00888e511ce024c64e800711b6058468781b7004633745c1867115e2137c53d811d044e104c29d851b0c8a2574608822902ba23842a48b550e2e23b46788013099209fc2358379070201a42e483cd028a12f435d8b3f01da317c14e82830c6e11ec00d88db08ae0afc20a84bb025e04b43f4819710ba0df4179401b88761f2458285ad126e23043be80a118d214ac2f4801a80470044472858b11c6001c46d82270356239c07981b70436025c0c1401b906a230c01740118b16001c46d88e3044e104c47088e902ba0044399889110f2190c36b81e703d2124c237879711da006c47480110b16001c46d88e3044e104c470815d0e6621e404e88590c7a0c3c23788ed0dae124c29088e70fde0e0c13a814305aa015200dc8eb0dba214c3e183e708c213b430d8023015a1a740ca86b6802323a401580110076163c0158c0f0b162e0c338800715e2236c26f8a7b023a146c4718227082619144ae801118be2cfc5a485b90c6e30640ae85210a7608a423d8315010609141878c9d062e23a439b88e10a922d5438b826f042e078424580270222074c0dd81c3032a1f2458286310b5a24dc460856518d214ac41a836711ce006c23b8d0f0b7e00f43cb889d0bbe064201ec6b1102a31f463a82a300c100ee47581cd113a214c117815506f2004c47340118056239c008858f11d6214c47486dd113a162c00388db11c6089c20988e102ba1374137885903c21e5c34e83e7008223ac47684c904fe05142338143032a0cbc0c7876d085100462c78010803b236c36e885307c20f7400e401b91c6236c0ae8443056215840b28125032a062a008c58b170619c40038af111b6137c53d811d11c6089c209853b0a3619144ae802b181e08a459f8b490b723064239836d11ea239c47088e902ba1c5c34884dd04de216412481e103ce07a43cb82b11a1e016c2df8c25185a01b464e801b096a120c3f68c5f0076253c2d48c6919be005c342883500d6162c00388e711ea23a446d88e302ba09bc3cb806d193a2e0c113841315e2137c53d811d167e2d242dc86710a3619144ae802b181e306423984dd04921a4400d84b50fda317c2d48c25185a253c6348717002e1a1441a84830076337c01e81e703d20ac4687853b04520db4290827f089600443e48631102a1fc402c406b99de01aa00dc58b000e239c47a88e911b6238c0ae826f0f2e01b464e8c2503c2089c20988e110b2137402d85bf03ce07a41588d0f170619c457884df14f6047429d851b0c8a25740158c0f04522cfc5a485b9183211cc1b687170b9213bc25b8cef070a01e42c58b83000e236c471822708262bc426f8a7b023a2d242dc86710a3619144ae8c0f183211cc0f085bf070a17e46128c2d129e11e447487970a7608a41b6815d0a421c5c44e86dd10a61a7448887bb0abe0f9c28480ad01c6074c318819b05d61af464e8c5f003501e62fc8cdf023a2d242dc8c1908e630b44a7847909de33bc62f8c69002e1a1441a806a80db238c46d84dd049205741378691044e1af42bf838306d2085c0e0830d04f2044413582ef06121672035c8c3005e0d342a385770411018647082c30aba17ba02dc8ed099209fc277814508ce0654121405998be162c5c1800711b6238c113841315e2137c53d811d169216e460c88e90e2e006c3588cef099200ea020c5bf041500f646d822702ba00940e9819d04d60f7c0c6403b91b61b74176885307c20072017c631102a1fc4671865319ea3424369402b91ce23a43cb85230b1e162c47181b7000e236c01988e9044e057426e826f042e03cc14188eb04d60b1444e88530c5219a40ce81950256142c23b40298356060a011c8eb10a623a436e800711b600cc2c588e3044e05740598387033a066c0ca812b034a19a415d87e0804304745a485b9183230b44a78c690a56005c41a801f902a164c67186750d4e1b6200ec3e70cd1006e616894f18d214ac320801791c215245aa85e90dca13f446040118272101c1ff400f89fe085a004c55d116e17ba003c0070052001c382800904761d92004c01b001e004447488eb113a1a0c13587bb0b16238c003800911ce06dc3838705002e077c1208379003a125c43a82830a5e083200ec58b11c6001c00488e7036e0de400d84e909e2003c00888e911d62274341826b10aa1eec2f08517104e16440d885b303be222458284e319ba024c64e8553184a1bfc608856b0c4e1c2400b8b571a1e13341208671170600740a0813719de04d40118021042a018c102806f0a0e0e940f88b3f0a6209e40fe80591692160c2b882ad067a2d7c4ae8a6707d20e3c1be889f116629ec47c8913086211e42268aef052e31ac00f40238b16238c008800903be222400b80070e12003c475801b09e213a447486ff19ba138c3dd88550bc2145c413889d0d0609ac00e814119de04dc01580070b160024473837711d200440078591026a23ac44e868304d621543dd85e10a2e209c0d885b311c6077c4448b0509c633740498c9d0aa6309437f8c110ad6189c384801716ae343c3388b830466099c0ff8047042629ec139812305360d2462f83230b0611ec63a895d072e008c1538a67016e02d4167402b8b0a1932014c6ff11c9007e295832900d5007658288e311ce) (ReplayFast.packedGroup 6 0x244c141847909fe1a4401580e90686317c59f86310fe20082015c8e500661e2416682d1089a21ba014c8e90b16238c003801b0e121bfc473801d11d6227447281b70e0e1c1447685670026132423588e1028a07fc1fb85850c76050c428850d0bb218fc41c84e50b1a09ac20b806312a1007647281b711b6057406080630051006e2c588e3002213ec27c88e90036007447580550b16238c00388db044e057401582410b1e0b7a02ac8e50f2e214c36e83b70b961684020c127049900ae008801b003a00ac608856b000e236c47584e311d233742c588e309f6327427c8d0f09d213c43388af109be29ec08e851b044e057438b8b8311c22d54322854908de012c4ae822900821e6c3cc8a67007631d44738c250aa622cc218803d0376070c0e785df0c5e00143f8828f064a16e460c8913080a20d42c9867505c6140c2948d070d4a338c40a8c7d090219cc4604041805630442b5858b170619c40038af111b6137c53d811d0a3619144ae822911d2238c00884fb09f2006c470846f003a00cc47584e30f76337464e8d0f09d213c4113815d0e2e172c3948c75160a16b449c85b9183211cc1b684d70fe2244c20288350b2619d417185030a52341c46186a519c601040e7881518fa317c634403d91ce154c608856b04523094459843111b600cc47584e30f7633746878af10312063c0208459025600f428b8c5f04a2207c58283970b76039a01dc8e1116e00ea020c8db0312063c22c812b0a2e15cc424401f98d620d463e801e807b239c2a98c110ad608a461288b30862236c0198d0f15e20624226810f18be2c140738396807723842ae81d50bdd00be6778c1109c63274687811d0b961ca458285ad127216e460c847306da135c3f8864f0cea0b8c28185291a0e230c41a8913080900ae00d858b11c6004400e88eb0f7623a444e84fb0f2e0e1c2e585d90e621d9200ec58f0039008e4728c89191612643c28747047e0aa43ac8180803b23a42c588e3002213ec01188e50f2e172c399852309f216c463a8671000e2bc446d84df14f6047428d86051706303c2238c9d1a1e13a4278822702ba1c5c34884dd048223845aa86450a922574114801d0b16238c00884fb193a23a427c802311ca1e5c015803508b6337c2d88c7509e2001c46d815d0d2213a425f87ed0ce22bc426f8a7b023a146c3028b83181e111c26e82410c8a25741148c25116610c411387170b9600bc34582a9093218bc3f887331a1e2cfc5a485b9183230b44a78405106a1214671881518fa317c634401d8952317c00e84b308f62cfc66f87ed169216e460c84d70c6e11cc3f8803b19be1c5c0e78597160a20d42d68485126e338c46081868077090c0888cff184a00840178623093100be66f87330f2e343c08e83e70e8e2c1462f8c8b0b5a16a431789390d52165c3f88c19106a30b435684848057162c471801109e2001c46d815d0d2213a425f87ed0ce22bc426f8a7b023a146c3028b830046303c22384dd048219144ae82290036239461288b30862132425b88e10a922d5412288e909f61e5c2e5873309f216c463a8227193a343c38b81110382073c087862f160a16b449c86a9183230b44a78405106a0d9c01782950056214c66f8485167e338c49b82d8805723943cb85cb0e66327468783f10056238402588e50f2e172c39885a10abe049c14888bb0c76171a015ccdf005500be08e85ad12721aa460c8c2d129e33bc53384750dca31ac63e8815030a194c1458b3f09a500ae2428ce3102a31f462f8c688047239c2c588e3000e236c0ae8227002213a4278812908a618a40db8029012e018c26e871906ee0cfc0ce819b04e609a449f841f10ba0df4174401b8b1e00bc2c588e3000e004427d88e90e66067c43c88e50b961e6c00d88eb11ce159c470811f0c7a23b42358477028609fc1fb87c311b600cc448849b0992089c0ae84dd00ae21640158023065e104422c83188037006c473402f91da13242c588e3002213a4474800711ce004c235847707ee01cc01788ed04fe11ac03983f7099213a427888db044e0574290801b080623942d887970a4612a43638081048500be01788e911d6162c471801109f61e5c36e88530b961624126402f91ca06dc1bc84a901ba163c00388db0066004c2c588e3044e057426e8195082a063c32f84ba8057236c01988e309d213c4113815d0d2213740ca8189089a1274437857106fa033406a833a8047236c019822702ba18a43a1802d033a0654051401791d60a4c36e8853049900462c5800711b6238c113841311c223a40ae80110dfe23942c287050e0e2144473863b047606dc1bc800f02de09e414188eb04d6227428685d909ca20e431f842d10cd00462c5800711b6238c113841311c223a400888e50066005c399846f097223b426488e7012606dc009827f08d6172c35d879b005611ac47281e904da0fb40ff802304c900ae2c7821a801f003c47140238b1e015a00dc013036e23b426488db044e0574290827500c6060a00bc58b11c6001c00888db0046239c00d8017044e163c10d401791ca154c2c58b830ce2001c57888db09be29ec08e88e3044e104c29d851b0c8a25746088229184a22cc21888eb0f76138c0498c9d02c2343c0db88e9113a3374019815d0e2e079c076826d06f22cfc60c89130506317c3328c6904d6)))) (q (q (ReplayFast.packedGroup 6 0x1fc4327867505c6140c2948d07118620d42958c5f18d10036474858b000e0044000800311d6227446d88e302ba23842c288510bb21c2437f88e5000a13c4274823b001200e441c850b04d6138c6128c11170619c457884df14f6047428d864512ba22cc47385530e2e2c142d689390b72244c23c856b0c4e10c427c8d0f092e024c64e8cdd0d2200ac07483430c621fc459f8c5f0041002647188e7036e236c019822702ba23b41dc846b0cda09fc27f81ff00c601f4178869109ba0ddc1098261006e06a41fc40058002162c00388db11c6057461286ff11ca30442b588e70aa6189c0498c9d036e1c144748011000619c457884df14f6047428d82271706104c02b805b11c219142378d0f0b0a257442888b3047610c400783b919de163c00440038e12238c37f801d11cd000600888e90b16238c00388db044e057400088e5000609040ef888904420b7c04c80970f2e172c3b1866d11d623b442986dd0b4201041db400380022394008868d11d2162c471800711b6089c0ae8797000623ac485889d10a61b742a685a1025617641cf861b0ade0f9c33488f3047a063c2158667000a00341f881271175003647188ed07760ee413b84ff09ba06740ca83f8800b001c46d823d0cce23842c588e3044e057427d809d0c861b5c42c819d032a07842df88ed04ee0fe2001c8e9000223943cb858b0ce2001c57888db09be29ec08e851b0c0a2e0c60784470c8a257411488e10a922d5400888e3044e057438b852107620ea41da83b31a1e23b467784ff08de1a4426e801b0492000c0e081bb0f922c142d689390b723064239836d001a3274473800511c222dc030400598ea001426b84e9092a005c66f87f1184a30b400f806306821d8c19a804f00a215c4069400591c60ed41d983a919de0ec468788db044e057438b8b83001e009c59f8005126e337c46083d10d8a004c67f401f86de139c327894f0cea101435a401791b6214c36e83e70009004e1e183c50cfd00362c5800711b6238c00883b50766057427d800f0afe239a001c58b11c6001c46d8011076a0ecc27f84dd049223a447083a911da11bc67783b11a1e05741138521000223943cb867115e2137c53d811d0a3618145c18c0f088e19144ae82290a922d5438b8003022200340f48063006a085c36b836f08b613a42d88c9d19be172c63a8023160a16b449c85b9183211cc1b684d70fe2193c33a82e30a0614a468388c3106a165c1e888c1167e24da002c3c9078e19a2001c8db0222009c3b140018b16238c00388db044e057400082410b1e0b7a000c58b170619c40038af111b6137c53d811d0a76146c322895d11c61c5c0ae88e9002223845aa8029005a239c00084f9092e000c11388eb00761a3427884e918ea004c0e181cf0376177c00285d7184a138c6878553193a337458285ad127216e427b84310c5e1fc44bf85890ae2005c5338c11122602a460c84050142007a009c8e100963274475889d19ba236c0198af10312063c33e845902561b74424858d0bae1ffc017879b0f32299c01e40038022000424a848d0b16238c27484f111ce06dc474802911d6227400388db02ba00cc346822711da004c1dc846b04fe19b427f80630d22137400181c1037e199c19f8195011624fc20b8411006e0e7c015886f06fa15c404680cb0179000e473800711b600cc476846b0b16238c113815d04fe01f40db80110cda018c1bb88e100260ee427f885909ba1a44678800109f2343c24b84e909e2154c01688e9005223ac44e8cdd170619c457884df14f6047428d864512ba14ec34687170312063c33e845907ea04ac36e86db0daa16346088b05045216b449c85b9183211cc1b6891308f20154377800311da11ac01f81a902d5000e0d982e902860df42b8813b019a0cbc33b812d0446055c0988003022a044a000c58f0b162e0c338800715e2236c26f8a7b023a14ec28d864512ba238c0ae8029005a239c0db85530022015c02c805b0bae309468781bf03761f240e081bd11c223a423788eb09c6327466e854916aa089c38b84dd003609bc10b8249033a066c59f81e901da122424f806500020ee40438b0505d613dc1188cef0b5a0ddc2188937068223043b4877d08f21b1463a88b70bdd016e1df83c1001d0166474858b000e236c471815d11c2004447381b700ae11bc01488eb09c6154c0168c9d113a33745c1867115e2137c53d811d0a3619144ae853b00661a341138445031e19f4687805f0dba003c60883b9045233bc61288b3086201640038af10b16236c26f8a7b023a2e0c2dc8b3f1691016601d8208801323ac2718cdd11c2238c46d822704de03b4004820880af238c0ae88ed00260ee40074055993a1e741b985cb18be103c3948c6918ea1bd2016c58b11c6024c47340298b16001c46d88e302ba00441da83b311a20f1447388e311b613fc26e8249044e0574019811108a604a40db83a5001e018c274802d067e09cc193401b8922123410d40118b16238c00388db02ba089c00882410b1e0b7a008c58b11c6001c00d8709002213ec27c86ff11ce0074475802909c61eec474889d19ba30944728c110ad6154c31381b7193a343c27484f10ce22bc446d84df14f6047428d815d0e2e2e0c47086450b0a11bc4ae8851160a22cc11d85d9007216b42188379107224e427285b904d6) (q (ReplayFast.packedGroup 5 0x29ec58282e3009209546728014801b23bc2378aef0f6a0bfc2c1895d18221f3c39982db129a174c0028c7511b6343c00c881919be309440587f911662c146778d010b5203ac328856302cd002600088ef11ce159c470863d11d21ccc1d788310fb61d92003c00311b60004477858b11c6027400388e511d200243e780b10bba0eba004c00111d2239c2b388e10eba23bc31e88ed08d6103413f83831122236c00388e510b61ccc37f8713028a0ff409f804505420ba411c83110c1e1b1c299830b0155001e2c588e3000223bc00387cf11da23a444888e7070606dc14f856704fe11ac470840d0c7a1d74004800111de159c470863d09b612dc41d400983ca002431287330e2500264768313057a1c4c28040078b16238c04e800311b6000447788e707060a7c474800711c209042b38733075e174c29a800505b617742de84b706be02c440c837100a608cc2938206800f23bc31e83ae8007236c00088ef0b16238c0b988e91122001c0018008800f23ac2f088550e6615540034009800223bc2c280be800723a400088ef0e66224400188e5008630442c588e302e6343c0ba8aef0f6a236c5c183af0ba6161c16d81e10a3a206430e84b703d608cc66f8009000223bc2c588e302e6174c40c82330e660b6c25b88910b0e23841d781e111ca05c44a1816d057a0d740ff88e706e209f40b78383000a1ebc02980750d26081a004cc9d0012001445187f91016239c6128c7518be2c146808cef0aa6189c2e5847b0f2a1e6c0d68a670a6203ac2c1856312ba244c31b86ea801323844a188ed05c2050403a83aa800f23bc3e18831129a0fca002c8ef0e7e1f3c1b140038b16238c0b8816d02ea05cc46d800111de216c37f8697035e210c32b88eb046623b420688e70ace09fc470863d11d2224439987970eba1c4c17b81a705ce0ba44ab88790b0a0af43128271060215b2000c0010b16001c46d88e302ba1bfc47288e70aa63094608856b0c4e2e0c3388af109be29ec08e851b0e2e004400188eb11d22c142d689390a82257445984310d1a06dc113800904820b7c04b866d11da110401884e319de001427c8d0f092e024c66e800d167e0b5a006cc9d11ca239c2a9891308f218c43f8864f0cea0b8c28185291a0e230c41a852b18be31a2004c58b11c6001427c8d0f0022125c27484f10002001c46d815d184a1bfc4728c110ad6239c2a98627012632740db88e9000623ac44e8cdd0e1219c457884df14f6047428d82270e2e2e0c47086450b0a257442888b30476176458284310b5a24e42dc891308f2002427180391072142c135802503fe003404b82110cda019c67787c90c62) (ReplayFast.packedGroup 4 0x447782b5053e076c472885b01621dac10e4013993a1ccc16d88790b96228c472879b0f2a1e64021855314ce06b4313847b0019004600088ef11d2224400380030d1a1acc470400f88661b9a004c8910c7a22bc323400780061a3400088e90ba6162c471800711d623a400088ef11b61ccc33088e10482223c001868d081621542f085550ed61a340f0864b043a10cc309400791ce001c26788e0800f000447788e900061a3431e83ae8007236c00088ef000e000c004873311d1002600088ef11d6223c3e188550bc2163426580090c96192416d87f903a2182c2fe88e8801323bc06d839b02f21d143fc880305120e8c0e84003800223bc001873311d1000e4768007000223bc475888f11b61f0c42a80030b16238c16d86070b0e12dc0f0864b0c922384120814103ea0d64428846101461742003c00315de1ed446d800111de162c5c188e3000e327400487cf000a31d44748733075e11bc2e982db03c223845ab84b71152228c120821d18be239c43c85cb033e2394608879b0f2a1e64021855314ce06b417f858312ba08a423d800d08ca13ac27a8437085e0bd461281ff116601dc2d48b3f071218d444f891318321014634883518fa0d9c29381d7020e1f2411e806f102a027c0f982e106b607f467782ad030a0bac68380470bee))) (q (ReplayFast.packedGroup 3 0xebc39985d30a6a192c16d800f184a006425b88a91146343c40c8cdf04661fe4404880b160a340402e8cef0016239460884470aa6189c23d800d11ca154c6128c110b162e0c00584470c4e11ec0ff8c7516ae238c3da800111de02741b8804d00ee2cfc2c18389113e257448984f71832135c634840518fa0cb432785f305c609542948d07118602bc2ff834d0f92028405380710bc9003664e85cb0f361e543cc8a67035a0032009c00111de23a4448800700061a3435988e08023317c474800700061a3446d800111de162c5c18709086a239c612881910d6004c473858b11c60044120800301121c24003868d11b6) (q (ReplayFast.packedGroup 2 0x235c2b8400191d2000400388eb0b16238c00282410006089c0ae821f0cc5001e002800111de239c00387cf099d001e00088e90b16238c00282410006089c0ae821f075d001600088e111d223bc31e83af0fb61f743b24003800223bc2c58b8311c6236c57780030d1a001c4748c5f0022004c4738009000a) (ReplayFast.packedGroup 0 0x11be000c00088dc8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000000040008800000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000000040008800000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000000040008800000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 155, 159, 174, 206, 219, 235, 250] 0x400080008004000000040008800000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
