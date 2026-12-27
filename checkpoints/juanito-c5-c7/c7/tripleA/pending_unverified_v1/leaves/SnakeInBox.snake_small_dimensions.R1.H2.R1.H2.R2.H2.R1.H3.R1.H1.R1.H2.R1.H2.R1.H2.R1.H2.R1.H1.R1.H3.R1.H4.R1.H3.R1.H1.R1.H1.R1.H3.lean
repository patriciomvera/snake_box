import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xce595242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15e23c1780f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023f47687d)) (.fork (leaf 0x13a2344280d) (leaf 0x143856))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe0dba24c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xb5d642c6)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10c611266)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14a23444885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce38c33863)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xecdd2254)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13783e)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 1 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3bc7386f)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd3da0246)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xe6dc6250)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xbb56f238)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1358ba)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1922a444885) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xdc5b1360)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x119802)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x106e06262)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422644a819) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf1ddc3b6)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc758730c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11fe3846e)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 3 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 0 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c244)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xf8dea25a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1a625c49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe3dc024e)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xb85692d0)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10e615428)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x18e23c43883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c236450899)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x131832)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf3)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xefdd8256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc3d8023c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1388c0)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 5 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1e23b4688b1)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xe21a428849)) (.fork (leaf 0x1422744c821) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f82e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x2023f4788c1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe95cb252)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x11562326a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x11e23445883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x18a19422805) (leaf 0xdedb624c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb355f2bc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x109e0c264)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5a09406805)) (.fork (leaf 0x1762744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e13c0)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcad8e240)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13a8c4)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x104a07) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x122894)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1322540c815)) (.fork (leaf 0x11219b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf7de825a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x11518d) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe1dbc24e)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x11b886)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10d613424)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10113f) (leaf 0xd95ab248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b23244c889)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc3)) (.fork (leaf 0x16e2644b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0xee5d5254)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc1d7c23c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11b62f26e)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e23bc688b1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2342)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822844f899) (leaf 0x158880))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f125c)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x13a2644a815) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xbc571238)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x11462126a)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1922a44c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdd5b3364)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb155b2b4)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x132834)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x5209404805)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf35df258)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x120890)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x12263d272)) (leaf 0x1161e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 32 5 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd2d9e244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c628c31823)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc216428821) (leaf 0x12e8ac)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe55c3250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xba56d2d8)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x110e1a268)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19226444887) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdb5af35c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f4708dd)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x105e04262)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13225c4a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf0dda3b2)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4d82302)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11ee3646a)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 2 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c230450899) (leaf 0x2bd))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfedf625e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x4c018)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xeb5cf252)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xbed7623a)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x11762726c)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19a23445885) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdfdb824c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb4561234)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf55e33c4)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x121892)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x126645274)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 16 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10117b) (leaf 0x128649276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcf597242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3a06c0a813)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf75e725a)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12781e)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xb6d662ca)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x10ce12422)) (leaf 0x1fa3846e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3105209411822042804) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xd8daa248)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x19a31446885)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1015fb260)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x60040)) (.fork (leaf 0x1ae2644b887) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11e80c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23bc768b1)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd45a1340)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe21b41882d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf025c)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2744c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xe75c738c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbbd70238)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x10416f) (leaf 0x113e2026a)) (leaf 0x1c237c6e861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10f1fb)) (.fork (leaf 0x19222442809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xb0559232)) (leaf 0x1171a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x107607262)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2a04c02803)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c828)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xc8589310)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12163b272)) (leaf 0x3d03e0780e91cc39054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 0 1 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc21741081d)) (.fork (leaf 0x1422744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf95eb25a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1a626c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xb956b2d4)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x10fe18268)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x18e25c47887) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xdadae24a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1a2334648c5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x105603262)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x7f07e)) (.fork (leaf 0x114197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf05d93b0)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc458123c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x11e635270)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(filled h 62 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1e23a458871)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822844e821) (leaf 0x2b9))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfddf425e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x2023c4708c1)) (.fork (leaf 0x13a25442815) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xea5cd252)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11d88a)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x1368bc)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x15626c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11a884)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x10a60d264)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x11e21c07807)) (.fork (leaf 0x13a26c4581b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf4de23c2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcbd90240)) (leaf 0x1121b1)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x125643274)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 22 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3c47686d)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x12964b494))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x13225c0c817)) (.fork (leaf 0x1422744d88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1a625c4a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xe2dbe24e)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xb7d68236)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10de14426)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x12e23c44887) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ba3344e88d)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1035ff260)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x6604c)) (.fork (leaf 0x16e25c49817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc2d7e23c)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x11c63126e)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1e23b474871)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd55a3344)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19231c24847)) (.fork (leaf 0x1822844e899) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfcdf225c)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc708c1)) (.fork (leaf 0x1aa2644a885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbcd722e2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x114e2226a)) (leaf 0x20238450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023f47d87d)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12689c)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xb255d2b8)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10960b264)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11221404805)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf3de03be)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc9d8c240)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12363f272)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x123816)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x15229c14827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xfadee25c)) (leaf 0x3a03c0700d119c33048050)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe5dc4386)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11c888)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x111e1c268)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19226444885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x2023fc788ef)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x106605262)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf15db3b4)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc6585308)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11f63746c)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 21 3 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x115183) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c629c528a3) (leaf 0x63e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xffdf825e)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x54028)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12a8a4)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbfd7823a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x11862926c)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023f47a87d)) (.fork (leaf 0x15a27446885) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb4d622c2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12223c0880f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf5de43c6)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcd593242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 4 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xced96242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e23c2780f)) (.fork (leaf 0x17626c4581b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf6de625a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x2023f46e87d)) (.fork (leaf 0x19a2b446885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba372)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb65652c8)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18a29444885) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd85a9350)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1d638c35863)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1308b0)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x5d03a)) (.fork (leaf 0x16e2644b887) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc216424819) (leaf 0xecdd23a2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc157b2f4)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1378be)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 1 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 17 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x114a27)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x820f41882d)) (.fork (leaf 0x14227c4d88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13a2644a885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe75c7250)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xbb56f2dc)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11361f26a)) (leaf 0x1181df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10ea1b)) (.fork (leaf 0x15222442809) (leaf 0x140850))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x119882)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x106e0640a)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1201c02803)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf25dd3b8)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc7d8830e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x139842)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 3 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 0 1 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 24 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd1d9c336)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xf8dea3d2)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c124e)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xb8d6a2d2)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1348b8)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14e25c47887) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc608bf)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1318b2)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7c078)) (.fork (leaf 0x10d197) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf05d9256)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11de34270)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 59 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e23b458871)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd65a5246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf21a42c849)) (.fork (leaf 0x1c23045089d) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12f8ae)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2744a885) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe9dcc252)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11d80a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x115623444)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x19623c45883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdedb636a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11a804)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c416)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x9a11406805)) (.fork (leaf 0x1762744d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf4de2258)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcb58f240)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x124e42274)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd0599244)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf7de83ce)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x340580a012223044010) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe25bd24e)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb7567236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x10de14266)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x112a23)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xd95ab354)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d232454889)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x102dfe260)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x64048)) (.fork (leaf 0x1ae2644b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xeedd63aa)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xc257d23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11be3026e)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 5 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd55a3246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1422744c891) (leaf 0x158900))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2644a885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x129822)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbc5712e0)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x114621440)) (leaf 0x20238468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15226444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12681c)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xb1d5c2b6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x108e0a264)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x9211404805)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf3de0258)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc958b240)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x122e3e272)) (leaf 0x1181e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x620b414825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xfa5ed25c)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe5dc4250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11c808)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11161b268)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15226444885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x2023f4788ed)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x105e04406)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf15db256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xc5d84306)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11f637270)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x111183) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd75a7248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1822844c821) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4e01c)) (.fork (leaf 0x13225c49887) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a824)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xbf57723a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x117e2826c)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2744688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb836e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb45612c0)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xccd92242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x126645488)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x102a03) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a624c29813)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf75e73cc)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x10d613266)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3105209411021441004) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd8daa352)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x16a2944a885)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x101dfc260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x43)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xeddd4254)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11e88c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ae2e26e)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd4da2246)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xfbdf03de)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1aa2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe7dc8250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbbd702de)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x113e2043e)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x110a1f)) (.fork (leaf 0x19226448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdd5b324a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10760740c)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10a20c02803)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c8a8)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x120810)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x121e3c272)) (leaf 0x1111e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xf95eb3d4)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xb9d6c2d6)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x110619268)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x18e29c47887) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fa3b46e8cd)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x105603404)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422644b895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf0dda256)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc4581300)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102175) (leaf 0x11ee36270)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1e234458871)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe21b42884d)) (.fork (leaf 0x1822844c891) (leaf 0x2bb))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x42004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeadce252)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbe57523a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x116e2626c)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0xdf5b736c)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb3d60234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x121812)) (leaf 0x1131b1)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x125e44274)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1fa1f43d875) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd159b244)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x14226410819)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf85e93d0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1a626c4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe35bf24e)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb8569236)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10e615266)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x12e23c43883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd9dac356)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1422744c895)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x103e00260)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x73)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc357f2fc)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x138840)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 11 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd5da4246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc216428849)) (.fork (leaf 0x1c22844e899) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfcdf23e2)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x2023f4788e1)) (.fork (leaf 0x13225442815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe8dca252)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbd5732e4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x114e22442)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xca15422805) (leaf 0xde5b524c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb2d5e2ba)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10960b414)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a05406805)) (.fork (leaf 0x17627c4e89b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf45e1258)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xca58d240)) (leaf 0x3603c0600b115c2b048030)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13a844)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 16 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x123896)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe21a418829)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xfadee3da)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe65c5250)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbad6e238)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13583a)) (leaf 0x3bc3f8700df1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13222442809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdc5b124a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc7e8fb)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x106605408)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b22844c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf1ddc256)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc6d8630a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11fe38270)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 3 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x117183) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd7da834e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca38c32863)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f925e)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5a034)) (.fork (leaf 0x13225c49817) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xec5d1254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc057923a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x118e2a26c)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a27446885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b9370)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb55632c4)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1338b6)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17626c4981b) (leaf 0x152874))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xcdd94242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x126e4648a)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7676e8ed71db62a045418a6b14da3b7c5088a311a8e298c770ca511226294a6a3cd4714913b7e5368a6b140e242c5044edb9dae3b6c50b4ed79dae3b345004ed79dae353c4f84ed79da63b5c4f04edd9d9e3b72769cecf1da6273a767cecf1da226ea767cecf1db23b2c4d289a7133626744c6897912e623b44ba4edd9dba3b4c76b8edb1d9a353c5348d471492299c5298a51139e27844f88a01142e28c45088a13140e28244ff89ef13be27344e289c701be144445d4d479db63b3c7688ed31dae353c7668ded1a8e3b5450a89a5145e26ec52589cf1456278450889f114013b6e76d8ecd14053b6e76d8d4f13e53b6e76b8edb13c53b5e7698ed713a53b4e7698ed113793b4e7678ed313553b3e76c8ecf131d3b664c38ea113113b5651c8ed5146d3b7676e8ecd1a9e3b6c76b8ed11da629345278a37147237b45178d47142a280c4f989e313a626f44d48ed5933623dc4ce4d47947228dc5038909141137b651c8a37143a243450f4edd9dba3b5c76d8ecd1a9e3b447678a33146a287450f8ded137a274c4f189f31406285450b8a07141228044f889e1139e26ec6a3898f134a266c4ce80ab09b222e26a3c9871a8e26226f6ced31d9e26a44d5899d131e37b44c44edd9dba3b346a78edb1dae3b447698ecf1d96286450d8a07140627cc4f189d113a627144de89a91356266c4c8801b12e625e276bced11dae26fa768c9b31d4626d276ececd1dba2812766c9f71d5a27e276ecd4f1dba27d26a7c9e71d4a27a276ecedb1dba279276dcedb1dae27544eb89c5137e26cc6a789b49dbb3b7476d89d89dbb3b7476689c29dbb3b7476889b09dbb3b7476a89989dbb3b7476c89849dbb34ec69c89709db73b3476b89c09d9b3b4476689ae9da33b5476889969dab3b6476a89829db334e469b896e9daf3b3476989ac9d9b3b4476689949da33b5476889809dab34dc69a896c9da73b3476789929d9b3b44766897e9da334d4699896a9d9f3b34765897c9d9b34cc69889689d9734c469789669d8f3b1c67e4ec999f63b1e4678cf89d7b3af45f64ec59d7a2faa761cebd17d13b0675e8be69d7f2f9475ec8c717c53aee004894300153ae6004894100153ade004893f00153ad6002893d000d3ace002893b000d3ac60028939000d3abe004891900153ab60028907000d3aae000890300053aa6000890100053a9e00088ff00053a9600088fd00053a8e00088f900053a8600088f500053a7e46888c911c13a7646788c711bd3a6e46488d111b93a6646388cf11b53a5e3fc800a9d2b1fdc0054e938fea002a748c7f300153a3e3f8800a9d1b1fbc0054e8b8fda002a744c7d300153a1e3e8800a9d0b1f3c0054e838f9a002a740c7cb001539fe3e4800a9cfb1f1c0054e7b8f86002a73cc7c1001539de3df800a9ceb1ef40054e738f76002a738c00b0f720022737c00b0f6e0022736c00b0f6a0022735c00b0f660022734c00b0f620022733c76f000d39963b680069cc71dac0034e618ed2001a72fc767000d39763b280069cb71d8c0034e598ec2001a72bc75f000d39563a480069ca71d1c0034e518e8a001a727c743000d39363a080069c971cfc0034e498e7a001a723c73b000d391639c80069c871cdc0034e418e66001a71fc731000d38f639780069c771cb40034e398e56001a71bc0070e52001271ac0070e4e0012719c0070e4a0012718c0070e460012717c0070e420012716c70b000538ae38480029c531c1c0014e278e0a000a712c7030005388e2e880029c43173c0014e1f8b9a000a70ec5490015386e2a3800a9c3315140054e178a86002a70ac5410015384e29f800a9c2314f40054e0f8a4a000a706c5230005382e24c80069c13125c0034e07892a001a702c493000d380e24880069c03123c0034dff891a001a6fec475000537ee23980029bf311c40014df788ae000a6fac455000537ce22980029be311440014def889e000a6f6c44d000537ae1b880089bd30dbc0044de786da00226f2c36b0011378e1b480089bc30d9c0044ddf86ca00226eec3630011376e1b080089bb30d240044dd7868e00226eac3450011374e1a180089ba30d040044dcf867e00226e6c33d0011372e19c80089b930cdc0044dc7866a00226e2c3330011370e19880089b830cbc0044dbf80120cb40054dbd80120cac0054dbb80120ca40054db980120c9c0054db780120c940054db580120c8c0054db385be00126d8c2dd000936be16d80049b5b0b640024dab85ae00126d4c2d50009369e16980049b4b0b440024da3856a00126d0c2b30009367e15880049b3b0abc0024d9b855a00126ccc2ab0009365e00282a9000d365600282a7000d364e14880009b230a3c0004d8f851a00026c6c28b0001362e14480009b1306fc0004d87837a00026c2c1bb0001360e0dc80009b0304840044d7f823e00226bec11d001135ee08d80089af304640044d77822e00226bac115001135ce08980089ae303d40004d6f81e600026b6c087000935ae04280049ad3020c0024d67810200126b2c07f0009358e03e80049ac301ec0024d5f80f200126aec0750001356e03980009ab301640004d5780ae00026aac0550001354e02980009aa301440004d4f809e00026a6c04d0001352e02580009a9301240004d47805e00026a2c02d0001350e01580009a8300a40004d3f804e) (q (ReplayFast.packedGroup 6 0x199c32f88c1118607640f850878aa222f26afc8c11aca357c0f850858412230a77bc12b1ded420e2f085e70bda22f4840c12b035541fe4668269050541f61e988d2a0f7233414b907984be0a0a83bc8d5045a41d61ee8f76a0e71d4c3a68e9aa0e306ac0da8d771bbe3a72837c0e7117541b61c481aa9cdf39bc73483a120b22352835c8c10bf219c431a5069845a088411788d511862144450506791aa214432f88a91141419645d851d129a147a831c21b04a94186107822504b9417e40d88191d3d41761e98614a0b707bc4605059903e208474f505789de13cc46c5055841e089412d4fa98ace3ea2829c8c5116a17843475051917a0d640b1504f916e11fc826c69d0889412e46082432065412609785571179411e0e583870781411611a8225201a410e2fc88c2a083058c45e503f825604bc45b903d8966185281dd011079140e6093813120213dd64608f750c6940de10d81cb206b0e1c0d5503383da2302791c8cd11961a7c7915029a0523212813d027199540c68148c86a05f40a4644502da04e3332815c8bb0eea13dc28d502999023acc6415027998e3ae46645025a04a22f27eac5a91fa94096780891f02c9408e1da83b102cd408611688c1045a089411a88c30bf218ca7f8cff1192d407e7f88c98a03b3fc464d501b861e10a41e25019994e0bfc654501799ce0e8467450159fb6179c78050139d6e0cea808c399072a3a72807c65f0d25403632888c2a01707d4460500991aa10b47f283991d39401e0b288bca00b13e406b88c2a0072314296868ea0030f2c48f83c49fff0a6c1904ffd8cb21a4a7fdc6670d253fe62b9815111813fde296868e9feb05ec1be81ac9fe71dcc3be8e9a9fe3324c75a8c949fdf14e43474fed907e22fa7bfc5b11efd3fae116825c9fd3231408582549fcf37746f481b29fcb10b46f084309fc7204c4444fe18f323a6a7efc7790f123a6a7eec8bd024e04e47804fdb839217a445e4fd99caa131c72788c1045a3f5e44f88d49fab169c74f4fd3917e3f462fc861a9f9f3bbc25584a51f9b039c7e5c067116d3f262fc861a9f8f018402d88d69f8b235444d8e5f114135ce45e816102c635cc7e1cdd71d393f0623f86f69f7f00ec23188b69f7b22f41af804102c13eb61ab8fac9f7720541c588cc9f73377c6f283c89f6f041c29888ba9f6b0f2449b83c29f6737fc74d4fb19c9e3a6a7d7c7931d353eb615083c29f573a6c2fe84bd0c653dd67ba8fa98ae23a7a7d3c22104763c6a7d2c3871f47071c1e04fa184ae24a412a4f9f889222da7cec35906b622f47cdc4690b313e6617682e9117612144664f978ab6153474f4f9585d60c827c9c13503553e461fc885f11a93e3e0d98f8d82ea05ec74e4f8b81be07ec0da4f899186216428286509f0f22ec3c2877f01d63e1603788cc9f0722e425e849f09d13e0621988d49eff16dc0bb8e9f1efb3ae474e4f7b857a0ae474c4f79917200f402388b70956138a7bbc43111a93dd646085670bf618d27b9c8bf0aa63dc625586149edf231478e868e9edb04140848f6b8d1e23127b4c10511893d9e6968d3c9de73bcc6304f659de6317a7b1cef318b93d867798c5a9a8f351c59f4f5f9a8e2cf27aecd4716753d6e6a38b389eb3351c59b4f579a8e2cd276ecedd15953b8e7718ab69eab3b8c55a4f539dc62aca7a8cee315613d3e7718aae9dbf3b7c5484f4d9dbe2a3a7a5cedf15193d2676f8a8a9e8f3b7c5444edb9db629fa7a2cedb14f93b5e76b8a609e873b5c52f4ed39da628a27a0ced3144d3bc67788a0c9e7f3bc45054ecd9d9a27f279ececd13f5353e6a789ec9e77353c4f54ecf9d9e2772775ceeb13953ce677589c89da33b444dc4f379da226da76cced913193cd676c898a9d973b2c4bd4f339d9625e2798cd2f12c93cbe46888609e5b232435c4f2b91a21822794c8c908713c9e46784029e4b233c1ea4f23918e09d2790c8c704e53c7e45b801f11c6008278ec53b020222e278dc69311893c6631281f29e2f116c2358f15804a22da789c5f91e1e3c461ee88c09e1f17e43028f0d83e62302785c8bf1e13154430a4f0783960f02782c8bf045a089446088c30bf21862781c10b020a22e445d8469094a138a780c16b11793bfe22e88b69b3b36741904efd8ad215d474f4efb8f06222277cc85111193bde0e281aa9deb0e5c1cd8e9c9de7315c7558c589a8f2cc47548b329db73b5c5328edb1a8d3bb604e809f11823a642678eb11d353b5e7698ed71dd93b6e76b8edb14613b4e7788ed3141d3b5e7698ed714253bc65038a091ddf3bbc45d84a9096a22e404888b69ddf025404788b7095e22e2776ca2d148a291c6f68a269da73b4c76689fe9da73b4c6a789ee9da73b3c76989de9d9f3bac76789cc9dd727144e38ee580e222ec240806d116d3b767718edd15713b8e5558eaf15593b7676e8edb1dae2a9c54a8a971dd23b8c5248a2f1462287450f8a11140e282405484d711713b8e76f8edd1d9e3b4c6a78ed71d9a2a9c7748aa915223b9c53e8a631dc627344ef8ee513de27fc5094ee9952e2a5451b890f14713b9e54b8a9514d6245c5364ee59d9e3b4c6a78ecd152e2a545318a6514a2294c5228a2d1dc627344ef89ef13fe283c5038a0901b2142c45d4ee394a6294454b8a95138a271c06d850d11753b7676f8edd15253b7e5428ea7150d) (ReplayFast.packedGroup 6 0x2a947a68aa31dce29e276aced51bda3d045214ed59daa3b644d08ed11dd63b3c6a78ecd1de237b45114ed99db23b2c798896312c23ccc4b988e712e93b7e76f8edb1e86294c5288f4514d6244c536516d96823f6c5a1516ba2d6230c8b688c51786089c5e0516ba2d623545e18673178145b65e190c7178145ae5e190c1178145a663b8eb118f1459e8b388bb193e0bbc64e5167993e1e4464e5165997e3adc660516399a24434667516199ae3aec66c515d9a2a345c8ae915f90b6230a8aecd17214234528adccff1fda340283acd071a1241d48acd09911a941d683a88d2a2af0bb4177888ca2ab3a74808834d0785454e8088f80a2a322ec07580e7120a453e1908d9d1b3636b474c51378066235a899c14b0282235a88ccbef0d3e2fc28a6cc0118061adc35588d8a27715442cc50e5a19a41026d0c8c11b4636840f55143893e1862843d0871f3944ae31988c0a28b230c27f8603201944be4618659225d3a3e14d88cd054a3a3c74b8e95058e22e48a2912b0a5a450c242878d21c9447e46281d1223d450e462829b119a0a947478e97228622dc3c690eaa28b45147478e931d2e3a5445d913b118616a42db863b117e453445e8359038e4464448888d107a20fc8995119843e44628a6d13b1186451475d8e951d263a3c15282a10536233418982c906320b1c45c85a90b6e18ec74b88bb119643e445f85f91182180c2d685b306120a54234914d0d3a1a6445b913721ee43bc8378fcf025204cc48284e71d3a3dec1f08eb51b663a6c7278e5521c6228c8088434a26f22e47478e931d2e3a5410c821f118a224444685370a521ddc3088e9b226e139a8a6c2c7117222fc465846911760b2446687010d96453410f8891107a1ddc3088e9b1ca6139a8a6c2c7117222fc23488bb21f20b2487b90ef20de3f3c82489050c2a139c7bd8e3d1ca643a675a8e9aa2770c6445d82bd06260ae415088cb054a3a3c74b90d32275439e1f883dd2205451e7298e9a9c1b17fc0ec88c0a28b0c6415e831305720a8446582a51d1e3a5c8a288bb1c1a451c462867d21ce16a446190d3227541d668383df1a11439e46290c711760b1c45c831906120c4c15088cb05360a947478e9721ce43e483a8213118622fc32c865f118223541ee842d075e0e9c0d8904921d212ac8a5c8b7229304a40999010a0eb431c45d82bd057243dc83790d3120a230c7bd86590cbe36cc460907511a9451e8a28e0d11760c6410c8683039609528a2c2c711720a6c4668e8f1d2a44ac29688c5228a121423f9143116d4516747829b119a0a9474b878d21c9450e10d90e703960e1c86e51418a1a143c8724e0d857a0c6418982b90542232c1528e951176383480690d3228143de45d88cd01d603b477288ef21ed450674b8e8f227544fe45d80ef1dde44f630e88bea27722ec10990f901d544e66928d269ce30f741f84e0d91760b1c18c82c906260a84465829b119a0a541528e8f1d2e44d487c8dfd1c1a22ec45c8e8f1d263a5c74a80eb01de086477788c5117e14dc30e86930c3216e470f90e71fb6087c824888d036220f43bb83b71ce2139c7008e9b226f393c2628e530e1a2362738cfdb1ce239ac22e84690abe17c42b088670be544d606380d11ef544ce46988c307e2440c16383dd07be22e446085f9201a18cc72d90f0a2634114460512f8bf2403281fd03f117d44b60888535118944ae3c6888ca25317e48675127858e234a72bce571d35449641f84151121448e10588c2a243139c45c511f84aa231288ec13b026e235a7e6c6190c363bbc4a38fcca23704f40a68e9ca11b0a7c8465119870e0a9415081af21f2232a88bc38d1d39445650e84c9143d444e1e28dcd078144465668573159d443e2b788d8a1bb43740d950f980de43e2886c35b11a5442e47780eaa213233437d89550df1441e17182e71d31441622288b6a207235484c90fca2033b4477550ff9ec6302c6258c21186d43f645088d4a1f72fbc3528bf0a1f32334772806721ef1bf487ac69d116d43ce19082bb21b543ae87590e4a1e312f42638e9aa1df06b449281b4a1db3b9403790e49fb707347ed88c4a1d723344a28700a1d322fc349863b0c39439e2db817d1185439637d88cca1c7227446a50bf89ca22e2863d0c7217d438629688baa1bf233414288f3050d437647881aea1b70bcc17b8e98a1b318d4460503d8aa640f286bc067025206aa86ac6930d2e041c12e4f9d86ae3e744654f1d9e3a0bb407650d3818a033474c50d18e261f5c41c50cf9182196431a50cd828e04e474e50cb918a3c7434850c98da21b6c46c50c7847619844614f7989c63de423688caa18b23142968690a18714b4176906ea18308d412188c5217f19a446050bd80de039a85dc8c5045a095a85cc7510eae3a6a85bc0d5200a3a626a6c8cd0506353414350b5827e051446b50b38cbe1a42858c8c30426082284cd099108e2302857c8bb00d203a2856c8c103b207ca855c28311993c2678488be9f0f1e0c7c350a982a63a72853c51f1175429629688bb00ce0bb407350a385fa235a821d04311814286429840111a9427e426909d8ffa224284dd09711d63c5284cc3e511a5425e45b8d611ad6008284ac0f11175424e27588b8a12322dc6b08d6b1e2a3c5c01d88b8a11f2304845860503b2230a846c7191199422e0f888c0a113))) (q (q (ReplayFast.packedGroup 6 0x29d47a5515ba2b63d227a3ca711e913cee79d8f46a2b729cc79dcf3b14a93b5679d8a589da73b4c76a4f419e823b5279dcf3b147546ce51f8f3b9e762882880cf3b14493b6676c9100a3d747ac8804f679a523d9a83acd2b1ecd3cd64b08f34a363258c79a4ec79d8e46c2764cec920e93b1e76391b29d933b248ad51bfa37e46ea8b2d16522c146fe8df91bca2cb45948b151bfa37e40b28b2d165204d46fe65e91bea2cb32ec8b251c5a38a47028e3d1c7238545a68b49166a38b471480e51c7a38e407a8b4d1691fe147168e28c90a38f471c6475169a2d232328e2d1c5205d471e8e39030a2d345a481451c598ea47128e3cc73238d45a66389168a39b47348db51cfa39e47228e8d1d12395477e8ef91dca3c347848b54d479a8e46e27afcf5f23b13d767ae91da9eb73d6c8f34f599eb247a28b6d16d16363d5a7a7ca991e9d3d1e5378f469d9f3b3c7784f3b9e763cfa767cecf1d993cee79d8f3c9d9f3b3c6a74f3b9e76276c79c899f1e6d3cd679a8f3112ed4286850915ea53b0b1494dd1911195461603791849f9b3f3445f50d5a1aa48ea873d0e711a5453e6b0914ea14b14ec85250c38a76430a78ecf1d11753de67bc88b89e0704447814f8b92223e2a8d6d1ad117940de2a89036a533129445f51a59016469294bd0b3118940f681e88bea19704148655089a18e4222831d0631189415682a88c4a047408c45e4ffd9ffa23127f7cfef11893f267e488bea52b44343f252939dca121a76fcedf1175369e6d388ba9fcb3f9446a52919d4200c2947cebb06e54a3610688c2a517081c46152899d5e048a943c20311854a160f588c0a50710b446a52818caa230a93fc69111893aa675485d2a4fb1a54462527b8c9a230a93cc64f118549de44c88d4a4eb147445d5273804622da938c021116d49be0b488bca4db059c45e526b82c222f2934c6311181499e32988c2a4cb18dc46052638c6a2302930c61b117d497e30c88bea4bb146445d525b9d561c32751cea308ed496637f88cca4af3ad43b852559d761fea929cead09353bb604c8eeca4a33ae43ea524f9d661d2a926c6c711953a9e75380f6a49710bc46a5249840a230a923c43511a9491637e88cca4871c0446652418d9a232a91fceb70f893a967528076a47b095c462523b84b6231291cc59f117948de1f888d2a46b0954462523384b22312918c59b117948be2d088bca45b166445e522b8b3a22f2914c5171175489e22588b6a44b03ac45d522389c622e2910c617117d487e30a88bea43b03b445d521b81de22ea90cc2851199485e14388cca42b03a445d521389d222e2908c01f116d483e752848aa41b1b2c465520b8d8a232a904c6c91195481e36188ca9d073a4c7414f7f83063dfa902c1cb24070e0c0d552019186386470d8652a3ff06bc0d5817b02ea370c74e51fd918a14cc34851fb85360f028fcc04308be22e28fbc6f711993e468508f91118547d63f087db1d3d47ce04b809b1d3145667588734a307088411688c310a223526d2cda51b52437a741ce83230546ae8d59158a3e322f41ac81609e1722fc2528f0aa3df16a440285caa3db17e48474ed99db2268a8f5ced9134145b68b68b44a3d345b45a351e7a2da2d228f2cb931729478e5c98b96a3c32ed45db51df976a2ee28b5d16b178947768b58bc6a2d345a463d5167a2ce32828b2d1651985458e8b18cd2a2c3458466d515ba2b6340a83ad0751a1545768ae8d18a3b745b45a551d9a2da2d328ebcb93173147565c98b9aa3a72e4c5ce51d1976a2eea8e7cbb5177947365da8bbea39745ac5e451c9a2d62f2a8e3d16918f947168b48c7ea387459c65151c1a2ce32928dfd165198946f68b18cd4a377458466e51b9a2da2d3a8dbd16b179946d68ae8d1a9dc73b8c56451b3a2b634128d8d0751a193b7676e8ae2a35f17842f183c09f373e6c45e51ad869e051c0b451ab87be234a8d4c17900ba43ba8d3cee500de019c46688b70d3a1dfc37b51a5901a20247c281aaa347019c83851a180de0e440d5519fa1a608228cec8bb05ca0334076519b8aa6154445b80671f25390e46a8e431c8e227a8ccc55d0a9e3a7a8cbc759117140de2ab85531f9640da8cacd5511ad464e45e859b1c2216628c8c75d059622e28c7c5e70b3146167729189214e1dec8c2518d8ef643c28c5c8b9117a166c31584eaa3133b940378516a30f3a0c74f51859c123a6a8c1ce191d3d460640488cca2ff154c2a88557116e019c0d6517d9f5216828bdc83b0c2945e627b900ca2ef3a4c74f517591aa0fdc46151738e9e3fca8a1c8bf0bfa450a8b8ce011c0a40328b7c5f90c39426620e88d521323b2c44f4f4589e213dc74d4edb8aaa152c82f4f33888e22da765c22f0cea23026d3cda71b6603ba76fcda51b5a03ba774c8b702aa05640124ed1916e007c47280229dd722e427384e51dde3edc4a7906e9ed322c47b44ee781a23a6276aced514813b7676e8ee39dc63b9c7698ef11d9a353c7678eeb1da23b644d0899d1dd222f476f88b7007e266a76fcee71da63bc47668d4f1d9e3bac7688ed91342267476f88b908be266a774cee71da63bc47668d4f1d9e3bac7688ed9134226744cd8edf08d622e276fcee71da63bc47668d4f1d9e3bac7688ed91342266c76f8aa3152a3d040568a1c9dcf3b9c76b8edf15463ba45204ee79dbe) (ReplayFast.packedGroup 6 0x6ac03390d9116e1f5c96b52ef91560e4c2e488bd025e22ec97791750cbe23044618fa7257a23343ff8f7d25d646b47c74e778a720e4c2e48e77025e14b445d82ed0a763e441fb82c111964bc479692fd1dfe22c478d4eff91963f6c41581ab240e019c77f52fd918604bc0e28feb25be230497dcf7f25c53cb61fa9175218223041ee8d5f1ef54b664698df10726172445e812f0a5a22ec0e3835925be3f9c970926ea1b3019c03788cd116e1ffc8cc4f7d918606b403380df116e4a348cc81d71ef94af645d806f23424bac0d64df1a53a37c296ec50524f138ae6128c21187630dc950d1db23b231ac63492a11de232dc8df4df1917a234c1ac8df0a5e34bc445d4df18a5a22ec6f888c1248b22f40978387038e4b7c6f492da9be314ec29688bb1be24be44698eef117a04bc17685370a523e449228e2b21aa22ac46a83f507ee230c89785f924ce16f415c82c11ef644d48d08d9511963ab491288cd116e1c4c92f8ee508ba43dc90691f725ba399472992d59c7a3a6a86ac8d3117a04bc45d82ed1f224354937926b03ca4b5426192bd25be37742058391223648dc46690d90582107488185f9119623544618713103a206c1fe92d8a57b07946f481fd2236230c2fc90d89c5707144588f1aa48b234c45e812f1f223e941c381c705820a9414d92df0792232c9228de925ba136c26184c7240e483473a8e7d1c564a543f492bd1e5a375474e817702ea4b9297cc8bd025e4bbc8ba88c1038e4b6a8bac6590cce45d296dd2db11794bde82f88d4a5eb05bc74e52f3a1924952978d08d0e263e148a852ef87e60fec46a92ed8cbe230a975c18b04024892974c29b22a1491692290f925cf171c0d552e591864b8e2fc9266a5c335dc74e834d1bae0f2296fc1b3036e15647e54df1a53a14b445d85c11fb622f409783870356019c45b855d0a9e3b940d98fe72342234c1ac82c1119611746fd8df125b623026fdc835106e481a6f8c8bd11a60d6445b8eef07820f2415082a51196491422e8f9f241a481c6f88dfb1cfa38ac94a87e925724af496e8e03098e3ca47968d7f1baa3a7296ec8bd25aa49aa96dd0cd24dd4b6616088cb0572233445d8f7b1b2a358445b90f72192466283ec03d116d436686c91ab246e41f47e652d788ba481a96aceef016644848fcc03f23f222da6cac08b01263a626cbcd971b2a3dec46952d386ba49aa968c2cf11a54b3e7dc837903654b3645c8469217d4b2e60d8c34a593306c61852c797e6301275fcbf3181147868f08ebea3c72dac8f151e596d64792813d02716a945b68b68b54a58b409c5ad5163a2c62c12767caeb16094a968b18b0aa2c32bac5854f5195822b4a7a7cac115b13d1e7a38f4e9e773cec813d027205b40b48b1d1bd22c53f367e688baa37b46f47a8915ba2b6458278ec52d1e39456e76a915a9db33b6495251eba3d63b3a951d1eb25453b4e8f58ed2a58747ac9524f3ba3d63cea813d1eb204d40b68f5902ca2c747ac8b151bda3d646f27a8d1eb1ea145868f59160a2b747ac8ad5101a3d644028d9d1eb23653b568f58ed4a54f47ac9534f41a3d63d02960c67b0fd54afe33d87a2a57b1e8435d52bb8f42122295cc7a108794ade41185f6a56b212c3f352b3909610ea958c86710c94abe1268302a55b102413c52ab90c6134a954c40708093b5e20382489da73b4c76b52a59da6296a953ced3254d3d067a092a4a5473d049515101a202295a8d9d1b314ad3b3e7678a56a54f440452e52a5a3662972951cecf14b93b567678ed4a36b46d469051c7a36a347a763ccef1d8d3d5e6768f56a37f46fc67251c5a38a471a950d1c5195d47a68f48cae9de7310477951e79882479a94fcc3f23cd457e60a8c289e63304c6144f37982a30aa75ecebd17fd473675e8bfca2d745ac5fe51d3a3a647328e4d1d3239140be81791c89e732d9c5bc4d4f96ca2de279ecb6516f5351e58a8d46a3772c5c6a35167962e459a76ecedd15f93d3676e8afa9e873d0c7a64ed79dae46ea766cf43237544068808a3c9d9f3b3c51e51b39d9e46ca79fcd231a4d3cd64ba8f34a36325d48d85165a2ca338a8e3d1c719613bc68e38caca2d345a46554ecf9d9e288a769cecf1da544067679100a36b344c8da515d9a224572763ccf71d8d3d5e67a8ec69d9333cc76451bf997246fa8e2cc6f238947a663691c49de7315477951e798a63bca7b2cc511ec9476e6278f649ec731347b151d998963d8a7b0cc491ec146e66238f609d7b2f8475e516b97be3af2762cbdd1d8947765ed8ec49d872f6476151cb97ae3b0a760cbd51d813afe5e98ebea39b2ecc8e651c9976247328e7cbaf239d46de5d691cea3a32eac8e85029975247428efcba723bd40c65d291dea3c32e8c8f051d39722474a817cb8f23a547565c691d49fe32e2c8ea51d79712475a80fcb8723ad478e5c291e2a03b2e0c8f151e59702479279dcf3b16ad351e5968d46a2cf2cbc6a34f5f96563d7a8e1cb291ebd3d765938f5ca3832c947ae4f5b96463d6a7accb211eb5409e8138f58a2db2c747ac4f3b9e7645b2813cb1f1e773cec581502d960e3cee79d8ae8a2c72bb479dcf3b15a146f656a8f3b9e762afa7a8cf3b15853d565508f549ea72a7c7a95161a2c23d427a7ca9b1ea13cee79d8f4ea2c33cec54e4f4d94f63d328ddca791e993d2e53b8f4a9e93)) (q (ReplayFast.packedGroup 6 0x235411288c2a6a323140e59234a69f1ff44038fa8a69b0e24466534b9eb22d629a4cbef04c22fc29a3cb0102fa2bfa9a2c857100222429a1c8bf0bf6152c930510f8ad6443a856cf0f215a230a9a0c8bb21a648727e7cfcf094a22ea99fc8c121e23a6c3039264a67b3bbc0599222a677074412e53398b6e16c474f533783960972824d049117d4cd622d8469116e232c83cc8cd053241e2999c4a324514cc605c846b24454cbe2908e6522114cb646a90c12505422684790892657430446a50e591d204c48725329a3f2116c820532784a63daa992c4a3116d4c8e1ae82a11f493f2e25284ab1f9622ea990c99b23f2267298fcb511c1a2d4a98ecc2f185a4c6436c84b909823a6a98dcce91dea339a98ccc2f185a4c1436988d8a62f2b3c0a48acca62b04bc095921f095622da989c8b71dca01bc88286a511993a3e0bc8e8ea62312ac22e92229f5f1e5c7d7530fa4264c3605380a11d3142a67fc90a89b43368486a8e98a6173abc82c53099ba63a7296fc2a125bd41e6466806b20f14c1e52980cf14a14c1661786df185941e683c88cca5b34b6445f5303a0be440a790ce151c26499a956ce151c22498a7d8ce011f613a3e02e81aca44f43348194f33916e3ccc4a292269e3b47d495ecfa924614b7e152829b21ee2332973cee525cd43de465845d0d3a481a6d5c3211b563dea73bce0b2171442e45e8d7311d249ba852c34b06a23a72950c8bd0fc63e6a962cca7228a32a279dcce920b2339a79cd1f51f354b6629d852d11760bb446982c111964b647e78f3900ce22dc22e915a9e7314b445d82ed11a614ec86192251ac236cc7bd515b9dca01bc033915a9d9b2334826d04d116d456e882869d11993b663bb88131125413622e904ca28b1e748a251bda37a3b647a48f53158a456c7a78aef22c23d647668f55158e2b6c57a8ee31e9a2b8457b91bb1622470c79c8f3b161a47045b18b5f258a2dd45b88b6d239247548eb91e322d646dc81490311e6247748e58ec117f22fdc5fa8c0f1816301c6128c21183a479c61e8c3925414b8645e81c703664b8493752d98a5a4b6445d88d30aa622dc852808b221636cc7bd52d98a5a22ec7c888bd25b2234c1e78e7721ee15642a688b7221636cc1aa8eb711624c0446192df11aa417c32f9103246d43de29688bb21ee442c8528db31b2e365287bc8bd025e4b644698e7721ee23341aa83cf071a404c75b88b70a9e4af287bc52d11760bb429d806f218648946b08db31ef54af645b85390a5a22ec17688b10a763f3c7c888090d4a4af446190f7211a0a0416088cb08ba3c7446a905f0cbe419c87388c125c6210c7474f1d8a5a22ec7c883f51e3a4b7e89a912f1ce2230278ec8cb0a5a22ec176853b1e3a489405a8ee51ef647dc75687870eee42e474d92df24194bde97b9066a1ef202445d82ed05820c846ce915111964a7415e82c71b563a64772806f25e2117490691211d5a47dc72987870eee3a6a95ec8b70d4a14e429688bb05da202429d83fd257a43dc84682c1255a08040e381b2a55b22dc465845d0d4a14b445d82ed0a76489477291f70f0e1ddc94e82c71ef648347568e9b25bf394c89050f7901222ec17682c11b3a4544465929d057a0b1c7bd90d31dca4bc422e91211d5a43dc8fb920d1cb21e1c8a34d5b84d6404a73bd2d9117a234c1aa83cf0a7204bc29688bb05da14ec7c8837f202639dc2ac88b7221636cc87a93011ab60a5415192df1ef5356e45d90f5064245441e083cb1ef6356c6c992dea60303147bd52df917a22ec04580c3018e41bc897801d118242d48034e778a5a22ec46982c125b20f3c1bf88bd025e0d548098db71b6a3adc73b81c725be3e941e491fb03560a546c28067116e153c98088d520b20e8c1d292ad057a3c82980c41b246d3a3e7478e9ea5ff24bc190510b8a5a22ec176853b22163c7297ec41b08424a127c2c41b0842422a922d05f21c54b6696c92450ab2429445b50f581763dea899d12f1181491645e88d306b214b445d82ed0a764b6490e812f214a0e1c0e39245116e06cc460855d04024b8c7bf88c2a23b44748998e9ca1ab35b46b39284a5f3018488e8e9d029605047e352ef8d663cb635488d8a5bb47e493652e391863e448ba92e2a28b1e6c74d52eb9aa2003446b52d9917a04bc29688bb05da14ec7c892d91cf6234c97585c10cfa3f6c8d088cd228a0b04465514591761a7434c88b711de48940da8db30402365446191451d663dfc96e8e9aa5d74a74296853b25b2234c9758f2d11aa22ac16088cb11760bb497788bd0a6e14a40e38359248a4be486a88c0a5df22ac45e812f117617241c992ef1e3607148d081ab119a019c87a4f2d87ea14b429d92d911a622ec1768f2d11963dec45d808b1ac222dc912869d1f093cb616088d29f1f071412e52eb917a04bc45d82ed070e071c73b92df0ab2065445b9225011636cc7bd4f7d91863dfc93350d99b363a627f3c4bb1d353bfe61786d9185938ae6088c0d253e38aa96bcfeb118139de0e381ab2342019c46688b70d3a232c6f8c2a106ba0f0296cd29d25b2234c6f883930b9222f4097852d11763e4473b88d511564b5c33e88311fb6209477f81ab1fce43f41af90d910864b6c46052d7a5b222f46f888d31cee2354455853907261724097852d11760bb429d82c111964bc49778f1b038a) (ReplayFast.packedGroup 6 0x844a325483917e520c74f4dffa44637fc85f531f96a22d4c98f8605118552165808aff0b56061c46154839f2e45de30092609dc307447704e7f9cfe45dc8715481917242fc4a79120a7a3256c9e8547f9ad23c32a3ec219233551ee41e90f0a8f333c480b8f56a47f1f8441d923ea8ef300c3588c00a8eb1ddc36a9256a8e723042fc9264a8e342a4566546f917212942979222a8db4484308912aa8d707540e8922ca8d34484a33c4bf21d15196110825ca5e322ec9bc92f0a2b7019c45b855322b5518e173943121a620f4a2f90f0a8c33bbc2528fcf1f96513ea279094a8bf230c2fc8f88a8bb131c460545b8572234aa2bd457117d516627884f72171515e45c8219117612948c89222a8ab3ea49155453a1ae4f240d7545185d641baa27c2e721a543a626590e9261951361708320a897230ca24c6590cbe2304a23c3dd11a9445e1bd9116a88b0e041a883c0a887128c45d54419cce2232a1fd229285e429aa1ed06d035e35d49e44f559d9609726a3cfbb07813f0e6bb8fc2a37b0e148fd4e2ba18208b493f53f780723de2802c5db06b222f2a1ac1b5286a06aa988d31111714e969d29004a7eb4fd49fb8e2aa6434c849fb93a527ea46f2816d3a5264240b27a6cf4d1a8d46ee7a691baa2cf3d348b351eba74a47aa951d3a5254544069d29100a3674e948d94ed5a74a3b527a0d3a51e814a969d2932125493d3e9908f4e9da73b4c7aa52c3a74a4b0a8e2d3f723893d469908f50a37f4fd48df5165a7ea45928f4d3f723d13bc69fb8ef0a2d34fdc8b45163a74a4c848b15027a74a4c84813543ba6422b12a1cd321158d3b8e7718ae0a3030bac8c09430a86f0ef41d98f92a86b377c6be8e9ca8673b2c7d49187118150c617782ed111150be7008e5b1d354f269e483c0a85b118423291f0a857233423f937ca85343c48955197901620340d552d3917a47c496988cb0072465a7dfcfbf23f222f2a13d0c111aa199c32f88c11f4e230aa12c01111ad352e0d581b31a96360c46b506b9d9641ac932900d1caa3d12a11c4a524bd5086339865f2479507e45d8f4524e95076389871507814b4e45e803d25a5506e0358ef6a11b0a5c8469206a8333b2c11691831fb2505e45288d4a82b0744a09c29b1dc1504603482f120dd503e36b86cf11b14da6465846126d13f0e6f28fc2a81b22e4251845b2445502e77284850355502601c88b8a80f0e641a683c8a80b00cc93652f582e64bd2a01c8b9025622fc98888b6a80330bc36e8c2ca7ff2354941924b1b9e0fcc74e4d53a4e23c7c6a988d6a7fb232c78a927123f24fee34f9206a7f304940968e9ca5931a648ac4f61a3723d8477692c89e8735d474e4ee186b20f0276ec77b20f32164446534da69a41e27a6cee31e9a2b9c5728edd159a24745674ed3a74a3b4c5368a6b1dc23d0a776cc431dda31129fbd29d19154fd66708fbb19bd3b8e77193219576412455e53a5933a4e944659321117a11bc4cd53a5933a4e9445c804513354e964ce899b264211ac45e4edd95be3b727a1d2c31e854d269a493a51195441671d8e9a9c7f38fc71d9104a7e711a491153a9a68e4ea446153f18cbe1a5a9f7c933246d4bc638d92f0a7db28749868a1ea7d72fbc1338bf0a33f467c46153e9a30623026a4d06f1a924872953c6590d2d454e8a988d49e833d046f692a6a7cf359c84553e5916e097c90853e39dfa48e29c6d113271a0f129f0cd4111ad4f7e1ab93dd85420f02705c3c512620f22703ce071c1640329edd0f122414f667578e9ea7af230c7ea9266a7ab4d8c93153d39ba63c329cbc81110064e5c7658803230d4f4676587fd230d3b2e8608ecaa17b0bc485e53cf87c23c329e6c60324bd4e861aa93a0a7970df40bd81aea72b22f49ca9238a793444c1e2835127194f1e45d847d096648a29e2cf572787343c8e3530987820f0c1c1837926114f062fc8f74a77f0a641c483c0a61733a49858ce6a30f460c1109186a77b31941528c62a6174c2c77a53bb980624b460053b997de09b45f853b7918a08b491953b5844248ca9d9c54b22794ec660e8c6918724762802d2c314a6294427d9004a75f294c27c8a50a6972b5c7608aef20622c249a5901ca75b2d645b653ab959e4ddc566534ba6962db29d4cb011efe2bfa8c3d187240241a47438e9ea74f287404e8a1ea00b28e4951900514393bb661789351859401651c88b925464b0c50f8a51200a3bb29d2cbef0d462fc29d1c7dd0d4248fa9d0c34f1d3939fe8718e7f1fad45f68be88bca73f1f643ef8e9ea73b2b3c77e8acca7373e1c7f98eb321a54e6646281cb24694e5e7d488c0a72b252c9175393a306223a9c8d2011d3d4e3e6038c1c9ddb13347764d8b9b16235a9c6cde51d394e2e45e922f245a1f7c7d4538396da4e0a9c4d37b0efe1e0c85e88cca70f215c4269352a30f48048c353798e264de29c2cee524514e0e80e9030a7032144447537f986e47629bec8cd0e224d7a9bdc7910f1e22ec9bcc2eb11994dde77e8ebb21514dd62ac88b6a6e73acc74d537190a222429b7d18311214db67d78fd6a6d7200c4088e9e9d973b2c46a53638afa4d8a9b4c6a3240d4d9e7028e491d354d96567911b15993ec67308fb0a6c715ec74f5361858622e29afc69d23ed4d763c688cca6b7214444753598efe23329abd1f91e014d568c1888ea6a7)))) (q (q (q (ReplayFast.packedGroup 6 0x418c91e92350432460c45d8783111d447e16388d29b9722e416388d2a7374e6c4618dcb11720b1c469539ba736447c45c51af878246bc8924efb9fda103ca52d0a111214e6e16388d2a08f411c45c82c711a5411e46090471b96230a892c1d51189372e7f68f072a12366494e831d061a0c5c18d88bf2286372c7ed9125273652944448d4711a60b0416388cb1df622ec252946f2a0a487c236904924d53bee45f8213234a3f3c824921ea94b0c6c18b831d2a123c1ca5288bf1fb63fb420a841710ea3f3c90f904925ce06ac77d91a100ce22dc9be88cb0582234a77dc8bb0a5e48a2a52c8bf224a3f6c7f68893111e105420b83c11f9e202490f88cd20924b9c83191a129494e6e3c188bb04264e6aa7ec3eb11a54d669ac83c0a24b0fbc46953599fda10541c493591111372e45f8dcb118a14e47ed85e129ea540493f83c11f764494850950307d6234a6e5cfed1b96450c6cc81d5042248d429c85e10bb653d41e09349082a53f477d8eb3098e4d0477793752425372e45f88bb0f0614bc252921f0b7e48a2823d11f11814e264628539259b231432c927ea23f447c46582c111a5447ea848fdb1e0e0c7418d88d307de3fb488f8659259a14e493f93890f521c6c82352cd863a54247ed831b253a3c1c4698fed223e19641f782c7062e1e9c3d2927f208e179c45e940324d647e491194571f9e22fa823c3c1208e3eec4445389aa123f6c783929d063a0b1c7f6911f0a7219643d7927f0ee61df43c190f11176484c10c8eef2711447e4629235043222fc45d85f928453c1ea84831d06364a7445388af12b21eb445987ab11aa234c46282c1058e0fbc7f681d51e0e447c1e083c3246a48f446084151b8a376c494888b2022230c9c38eaf10b24b3445e8dcb23f23902a84d29d063a0c3418d9509114e22bc4ac87ad11661eac46988c505820b1c1f783eb1fda447c783948f208e222aa47c8c1118a235485092471eee0e549c38225118621640e583c1246a37148088eaf259a22f46e591f91c83086445f946f117539ce73986bd1d3e212492752cd9172232c23492cd23ea488c8788e41240d3c1e7dd8f06a23f231446a93b7124642eaa84c8d3058e22e4a8488c50a723daaa84c2c711720b044658fed07de22fca84846d08d222f40e2931524d5542645f82c711724a7418e83172a123f3c911853926a15426a8482191175542645f9509058e22e416088cb1fda0fbc94e831d06361e0c88f88c12726460c20a84171126523c8238809119a541445e941b038a22dc831845d2971541645c846928dd447e16388b9117e12942978ecb0582232c94e831d0d2e508c91185f908d2230c45e8929223d5426a8495051fda0c74a838783266e4d6c461820f0396097299bc417266d541ea82831d2a0e22eaa47c8bf1172204c405948f102e200c4669415078211a42a8946b1c364982a84d5051fda0fac18e830d1eee103c850888f0f0622eca83c21903960972a82c2c71172231429c8f6aaa0723548608f76aa032314333927ea9ff01ac0d854fd9fe62222a7dcfdb03a23daa913d22711813ecea568fb324c94dd645f8eef011a4dd490f54f987ba3e02a60d4c1117553ae17d82fd117a22dc872926b24de4b6c6a08037027e53aca6690daa9ef46bca7ad00511a553ce1ca8377200153c660b93bb258d53be61c8f6529925362a76ce9f295e385493250a3828a42d414a90a2a9d722f445b826f204953a646093632985533645d88d71f8e5332851c3c306420e7c1ce90a2a9cf436c7bb54e58572441c19082f31ef5451e00e90129d4f0bf47534e039c06451aa71d157060a53868508f76a04b22ec45b94df00b601847e390b500664092a6fcd512435537692689552415536e23491209aa322dc78f921124e200dc6a888d6a7cf35b49f352e9917601bc97454d9a8f24ef4a6bcc692389535640994d38eee2232a68c3772825533e90d8ee7818e3b9aa66c0c32435532e7b291c518d253268ec8f631dda30caa5fc8c10cb252faa63c8c120f2191ca1454c590ae3a7aa61c8c10cb243c493250798eee41e2a60d21b122241baa41c857290552fe7d490f124d152f617c82f5228a3ab474c54bb918621449334f718ab23dc2a5cc52d0946488a7d1c3891f4552de16388d29f83233434e8fc0a96b359c74c54b39d023a1487e54b195de2bc457293171ea152be73c8e111d3d52b69318e5524c952ae3c1888c9baf37646eb8f80a94b22ec29994a4a6e322a49b84d9f9b3e48daa54cfed246d529e3c188baa94b1e0c91450b794a629449d790b71185528e65a94a1a2ca33aaa4fc8b71e6a005c8d84eab9d562362a4ecf5328754ec69d891c4a9372e840fc8b9ea92f202c4098803102e4d2443c88d3119a525c45f855124c24434a0a829b0782075470d82c11195386e8fa8e1b27294da69039369293309b445b548d960216ac57f51c598d64714778948ca92352446015497a92e22e416388d2a92f17249a488d3292e11a416088caa92f525c2e2922ca92f202c409881711a650544665495894e3a6aa49d3d920214d264058817117a4d2477088d2a9231ad4600548f9016205c45e93491dc2234aa26c2e105e60c826d2c8cd1b4a51329a4c813053623329dcd3b9269222daa46ccb7237d522e299923c9b9747c46e58d72a9132b3c9b18acca6db2354428936ca90f) (ReplayFast.packedGroup 6 0x2bbc5848f5916b22db480e90311d822fd46068c2723ce526c74d88d31a1e4f7c8e38c1724b23d5aa4dd3bd28ee301c6118c3d23b64ec667888d31a1e4f7c8e38c1727623d5aa7ed44126de53f446a52599dfe4fd2a20d36f117e06640d088cd04360864107878d29ee22dc09588cd11aa1e344618851251e22fc46993df119622f4461878d058e22e489884a51c6a507a947c80926b32294446536fa95622fc466936f26b208643c694f7116e04ac94788bca23f22fc46085f9227a129416388b8a51f22fc469928f22620b04465528f858e234a9acc8cd26b24a3a9b0c8c10cb24d82722d2091c8a481a9e0d3c111814a3e45f928f1196447c45e88d3058e44c645c84a521724fca88fd11f06b2234a9acc8c5117e1e3440488b1221622f409588b729ee4d6410f8213111a230c321927ea6df22fc0cc88cd26de44c4a20542ba1124982a20c8c50ef222fc40488b1221622f409588b729ee4d6410f9440a2631de471a821b0432083c461880909ee2164a0f888d094a22c445c810b22614dbe46687791c6a22fc947936f0432083c461941f094a22e416388d2a26342ec898923ca51f06640d093df11a54dbe45f81990342412446688cb26de0f041e28dc320224524092928ea6df2334465936f182e23143bc8cb3152e068c58c818f15fe2da445f819903424124621942b1a3a4964a4d83c911a6370c1ac902b117a1b648fe8e5d02523a7475d8de724ae49fc86094f90cce23041ee8309086d53e6184924aa4af2f3c88c931f1da650e47718ae515ee2c448e18b6116ea3d346a788bd273a2b6c5798b0d23822d745b891d523a645ac61788c5277a3d9c80c88a91a1e44e48e3947924ae230c5d08213236e29ac8ee8bf922be53e44608b7d1f52407c915902908d2472c9d28bf71e924fd47a98bf528764d2aa7cc23929f1495e27b885924ae0bfc925924703ee0f74899549b917e41241d59149223e4a3e72e88bca05730b40d08199117e2334465936f24b2347488c8c17179e23147b39019152e3b4ca1c8ee3263e2da40d18b19031e2bfc7a68d4f2092310c1e488d306b222f457291fd15ee2c448e18b6116ea40ac72e81291d3a3aec947939d07fe526c56d88c323922bcc27b916b161a44bc8e088c116fe2d747f88b71236e407c8ee902917f2472c8af8bf7253e30446128c3b23b653f489c946f1a1e471ca6c91d9186e308460594911d3e1804806927b0cfe386491c546f87ba49fc184932ca9fb231445492969cbb22dc2598461209d40ae3bc88bf0342063c8508e67251e4d6474e8129116d49661cc83c90696234aa15c8cd0ef222fc0c781990342087ca7b88b7026604a48a483c92856496474e834b11a549661f9928ea6ff302c8ed8c2126fe5362a15c8cd117e1de410f94f7116e452410a88c309ee231436c942b10b2104c92b912f05fe452e46091afa496249c923542ba52e217444a9256a95752ac45f942b117a46bc46687810332068482488b3115e229c46288d311aa086c10c820f229653dc46188cb116e47f4099812922920f141e4834b1d3a3aec92c8e3509ee2164815941f24ae1b9c4458611201a430418f923ca4b33a6c18f923d217643044608fa926c317e4a5654aba35e23343c094ab0e2e4a743d754aba35e23343c094ab11961c4494e87aea95706640d093df11a550ae8d788cd0f0222fc0cc81a10256049409688b729ee4d6410982191186231427b8f45116650aca5588cb20e71c4483987aea95752ac94b88d4a85723343c0871710121ebca15874f26c2232a8d7d1af11960b0446954ab86ba404415083c6a29722fc0cc81a10432382ca7b914aa217442c4625359896611fc29051af9fc23ebc46a88cd0f0222fc0cc81a1235e086c10f9359118a53dc45b8133025245241e493ff218222cc93f51af9f5e23548d788cd0e221e0445f819903424124a5588b709661a74a15847f209e202492c84611cba22f474d9073024a04b472590111c164902a55cfaf11aa233445f819903424524a5551fd901e1a6c91f54aba9560c6c1e24fe18f2a3f82a55cfaf11aa202445794ab2142397c74d87991c9a393c92590c1204247f29acc781117e086c10f88c5116a53dc45b812b117a442e2f38f6aa9ef12cca7ac47f245146be46691af26df443445f8199034241241e4911f229222f445b894b0966413a8d7c8cd0f0220b43f1942b117a449609588b69b9722fc250913d0c063824461821320c944669dc91191199447e0e38125025a068481d50478a5a12949144f07988a1bd46215509aa120fbc4695509863a54247839047223e372c89288c51fb63fb418d91af1a8e10549b7923c9b97202c6e55125aa12447c7ed9047253a0c6c2f085db224a22e429c94f529ee0f0c6e28ddb117a433445c8d73221647e445b9223095622fa892c2c711a5372e7ed8fed0bc2231491a923d082e4dba88fc8d3223e372ca848fdb208e3fb4783929d063a0c6c16083ef224a232c29c93590bce53f445e88bb280649ac8fc946f117d4d666a39358a9fb372c18e8f071fda411ca848fdb224a14e416088cb07de53f488f939b1b324a7418683170bce22f4a0191ad24d649bc8fc9223217e37fc99e91a726fa084ca2b88bf118649fc94b84a509624cb446a9503243643a47c28da71ada3dea9bed0711b8a06aa8d3c71b11f646948d35125918a)) (q (ReplayFast.packedGroup 6 0x30dc6198f651ec6535aaa7c37506fe3a726dbc14924a1541e45d878d2a0d36fe6df8db71e7e471c98d8f56aa9b31941528c62a1b3357c86c554b918a512493e55499d9648f2aa3d23504ba176c7658696aa8b086c10793811185550e1528ee0aa834f7c465534988fe4d22a9fd1ab221a48da746c8891d1a223aa9ec8c524fe4b343308f0caa77223c4ab8890aa7337440d58dc120e13efe7df846d117154de2349206aa6b301c8ec8c23186d4f8e9f188bcaa6723144549296aa63071c1ca83c8a76b4ed4462552f91662222a96c6031d354f96252810b117141f683e93e4aa57005474e5529872a4332a93c8bb24ba4b247a24fdf9fbe4b22a92c8c12016249c82d5425916e3c546a19424aa4708b493e552191aa36fc1f991529d2b230c32c85f9225e3a54940551f9e2a23ac938551d909e3b62a8dd4ed02163daa970d2cf070e4b82987c8c3296b216474d4e0b870e382a6d1cdad1b4652d2993d4ed1fb64c9a8f9c8c1211647cc9874f719ee222faa8cc8bd007a4ef27f1d37b05d60bb47f188ccaa2f22a473888d4aa2b03f47b7533da67a446aa13c24f1fb6509c78d532b849e3f6c7b5927d12a64caaa04c4b3094a502445b5513a9da094493f53d39f864f4aa21cee500de510c9145511871e0df48668e9d244e373c937550fa89244aaa86c8b30efe2232a85d4dd119551ae25892c8a93714b4a4d52c1a5821592753c0bd01f23a9aa0ac321057e436a99bd25929d1541e2429228a0db01bc836541b8a5a1a5aa47c2c1058e232c23488b89c83072c836537591aa3f5c4ae92769d173a2c74692769b4f3fb490f4f85a41a252c92050e9917a07448f85457899223028d3c8b921e2484a6ffd1ab1d96078c6ff88c124c64cf675d9362a7af4f5c40d91029bff433488d9262a73722cc7b5546fa3560fb4a2483dd24de4f569ea88c0a2673f6c0e28f6aa69722ac7b592971fb6230c9d2cf8d03693e667cc82ed245153e69468de921094b4e96993f6a18330649dd8c16a4af20948338e4d21c54d3e9a788c09d7b3af4461502b9ada422a92cc8c31cda215c9eb549ba96e22e28bcc8c310b245e27bac8d3117a0d6491b81e324dd511e42b8851288e3dd29d3d0d31d32230c0638ebd90a2197c80654fd8572234aa63c8d3246e367ca5b91ab226a434c45c88c3201a4a044378851288e531aa19d0a121094ec645e845d08be232c9dec35f24d53ede7ed85e7246953b6a768fb7117138b671688d8a6930e444664ec791761e44a0f5025a04a22f2980d30111a545968b28ec69dc73b8c57c54399dc62bda769ced3287153b608088bb0a6a04344624fb78a763edc4624e738d8239ca8c3cecb230d4be602d92f89cf339e4a764e1b9c3622f29cbd3972691439687288bc9b4336b46d0504f8572234aa7bd4f71175411e82388baa47f155491f54b9a97222e2a08d4111175508ea1188bea17b087c85e543b859a234a989c06726253f667658fd8a3fb15548fe547590aa51d2973d04925cd3d4ea0188caa25b38348915393918a4e4c91e4dcb901222229b7d36f117e12dc824883d243d4dbe45f9049119a4dbc2508dcb227a180c461820f118a14b489688b8a9572144806536fa6de086c46294ab0a5a3d4aa78cc1d183e53c460c4f5391720b1c4694f4d83320684a20d1490791447e32f9502a25b0b1c469536fa0924dbc46a88d329560664896911f0a5a0b1c45c511f918a42ec107911f11854a3e83c8e9aa6df23343c6819903424dbc10788c310a24a3ca2088cb27be234aa20c8d328820b1c45c544183420664466878d26de083c4618851251e52aca2088d327be305c88c8b9f117e4c7c5b481a31632063c57f8f4d1a9e44b454a8ed328723b8c10c8a6b275e4b0c7a48f5328762b7457c8b1123862d845ba91c90d1a2f448b588a719663d9c9628d1d2092253c89e921f0bf2180441d88c116fe3cec85d8ff11e7e46dc8ee8bf922be413c6788d0f238e3d5c0d0819911a64f7c60b93bd223222fc98f81a31632063c57f8b6918862334099812b117a2b949d58af315ae2c3457791c116122d747ac8b7116b2407c5b69029203a472c8188bf71d8230445fa8c25181a4fd48f38c211dfe30f474d91db28ee301c9d854418f1a083c461912d117e066482493811df220ec40094410a5a253ca19812b209f22dc22e904ea86722fc45e8469227a18048fa922b286648f2a20c8d3058e22e29b7d4ab118a14b445c82c711a552ae45f931f16d2068c58c818f15fe3d346a781990342412462188cd152e3b4ca1c8ee3295632cc9b788d5258a51044628bcf29fa230c5d0821504263474535878d115253dc83a88b71e7e04cc0958129117a2b948858af724fe3dac6788b110cce19ac33685e52636470c4608b7f16c240bc5ba8ff1236e477475e93a7094a411c832921f08f620ec4698d0f27564f7c8e38adb1196305c7ab8af322324ef4234914d161a2fe47988c0f238230945ae91e716e2407c81491cb29362fdca1d8c0b1ea630847a48c3d2586476c52891c509f631a474d90b923b213b461b84c526394e9e98f8ed328723b8c57b8b1123862d845ba8ff1236e3d346a7902f23ba3af445c8a39274e4a8c7a48f5328762b745798b0d23822d745b8901f2052472c5fd949b0586232aa4dccf11a3a4b1498f8c43119a44648fe93bd17ee4eac6088ad71e6e) (ReplayFast.packedGroup 6 0x53b490a95ad095622dcad988bd2b6204ac9668f6d21964c9c4609083289246b41c69435234654f2ad9ceef094a0bb4837810529da442aad7c105118a17847b655b1917a04ac4618201082206b29a5d5ad095622dc2528eef269620249bd906f242a53b40828db3118a3bec7b690cb22164c9c2f088bd025606d410088c3259a512491b8f7b2a724352acdcc21180e30f4acd547f91820f3c1e89227219a51fc74c4ddf824e04c474e550fa3f2565aa31d477271d364e6c08f0ca6974284404888caabf2354173955f220d55ae52993072ad556961e7835304ca0e340999012a13722dc6b5909aab5b56b4ab995a511624d2a815cda320554d2e4698fcb2b5a0bb4ad284ab116e129477790c320de485408180f91eda432c993910b0bc2420c45e838d06f604ac0da8d552696364c46180cd018a3dea9a5d10b2a024d2c8d688c0ab5b569440495ad020a518c9bd8fcea8c722c425588b7094a12c424f8eef111a2224308806711a641bc84a82e305ce56acab088d529c6230c8d583dd07b651244609463225556b6ad28809116212ac45b84a51dde56b49bd950f29da040c07c8f6d21964c9c2f08067242a234c03388b1221622f409581b51aaa06ac6ef95b11b2656bc4614d93917a4b34a2488c11f023ddcacb8d931b0a44daad8c8b12166230c06680c51ef5543ead6937b1f9d56b645884ab116e1294258849f1dde2234444861100ce234cad694ed09ae41bc84a82e305ce56ac46a95611186538c8d583dd2a1d558646a80c52ac1557e86d955eab5b234c458927f2b5a245490a95af11862144a24830b1eed56be46980cd018a3deaad6c8d320de425417182e72b5656b4461944929c556b6ab488d2ab57213c9b993a6a89f513c83755a987a2434c461929724fe51247bb55a7825649aaad2c8c5020a48caad1cc111e6e471289dd13b117954d617890aea7eb4124930537591aa19bc4229374a38b55346088c0d184e30ec8ed8ef3238a4fd463490c12a6953ce14d94f2ab430d640e883c8ab3f0f74786518fa31e22f2a38d471159d5676603959b983a532eaa694ca9fa33f4445f4f6185824a7490553919d124e42965d2cb1ec1566676993eb263e4464aa68adb15e62c348e08b5d16e2407c9518f49293a2b5c5778b091eb22d645b6901d23a2472c5fb88c317424c1c81891eb1d823d1c5fa8f51181a3b3c610916d187a479477991e11d7e3074a65cc39299543ee46180c5210950e645d848524b943ce15b910721e53d8e76991671dc64c7c88c954d1622470c5b08b751e7a47248b58ae715ba2bcc58691c116ba2dc48ea91b723ba2fe48af8f4f15de2c247ac8b5916da475c81491cb17ee304461288bd277240c47608bf5181a308461e8ef32376301c7768c1d1ec54ee698f93b8a3773b4c77191672a9a446498f8d4f1622470c5b08b75239245ac7988ae715ba2bcc58691c116ba2dc48ea91b723ba2fe46078c2523ce22f47a78aef16123d645ac8b6d23ae40a48e58bf71816308461e91db238a31a48ec8c39183a301c5fa8ec120624ee680e91e316fa45b498b8f511d9d55263429548a2cf3b8c8b393b9118646eca468b18a7733b8c9a391669dc73b4c7718adb27722304a1c931715c94ee67698ee315b650e48888ae6a63f4c7c45f5119a232232c9dc90fb1199459e5889166ab2f49ac7ee93a0a16742cc4624d5b8b2a47e49354ff5871204144628ff51d1f22c42f38f6c9feb234c109806f05d655dc0e388bd2b2a22dc07f88b908b653b494e82b9057a503491190d31dde4852acac21300de55dc7ed829b01fe22e4aca904922923e741e5559581fe22e4aca8469042601bcabb81c1053603e408194ed035a3fd47478175214a0f2c1ce901111ae09ac6ad8fed1ee63c7c777929d2445565616088caab27041446285db1ed956468558f1f2b1f0a4c14e88d69aeb06ac0d78d7527193b4e76993eb952e53b454a4fc9917e15447e453adaa9a22fc98f8b6916123d745ae8b71203e40a48e58bf727ea2fd476090311d9e40747ad93aca1f743ec9f588b6ab1b22fc2fc9422ab1755346088c2523ce22fc98f8b6927ea30ec5fa91db1d8247148188c69203a47645b68c3716b230847ac8c0b1612300c5808aff1d0a4ce2ac4cb0d161e2c0457785b7273a2b5aac3d173234d39060358e40ab0b561445f54ef9842301c61e8c1d1de653baac2c4a5243d560e477921cab0351e48e354ab918619bca55557f87b2454aabec857111955ee42a91569caf393472b53db9c5e38d49ed557980d655de1c4829b2879397645b85531cb955d646185f91e8a4032ab9c21d020a0bb47e755719e6a00648d853bbaa9a559c61d91db23ce303480b8cf11eae53649fa91d9182e30dc9dd8c07184555be10c810505d63f3aab6c38928f955ae28288c2a8ab515445e555d895622dc25884a5093e3bbc0338fcf2aba4252ab4c0c51ef551568fa9454aacf30446128c27182e4eec60553db917242e49ed556585d64ba2ab1c1b503f64892a3ec1cb28f9528e7789169196e528aab0c0cd21b63a64aafc3db1eed55760638f8926e6441aa82c8b90eb254129a9c859109e4d4aaadc8bd0fc617742a88f9aaab306acaabc1af1bd24fe2aa9d5532199555625e90b8aaa70df40d88de91bca3e029d1c83b0aba4e8aaa8c45d2971535e90c8deb0361526635194989ec7))) (q (q (ReplayFast.packedGroup 6 0x37029a5c3c90696234a813d027043e409c10c934aab8f4e44a6e524f8582234aa74c2c111a5543e42c877711153bee46090f1109244aa8b2c6ad29b94d2e4049027095622dc258849f118a22c49a594ed01fe432c993910b218e22f4109812b118641e485992cd1d362304469944922ca546477d88cb232248dc886830b2b863f94a875165a18e51241858f76ab87232c85f8e5329b94d2e46288b109561294777934b2b86459446194e90bc23dac78d84df09ba135c4699449249e571c45b80672055571e4698359295140ae4588809286254ec90d90a12055493e2f0924ea9d3202446288b122ca230cae1934b095622dc2528eef00ce53a47b58f1b09be137426b85390cbe1964460924f0256571c96388d324363a8c81087131195571e46288b1101250c4a9d921b2142234c815c6590cbe51247bb82f3057a40ac7bd524f8962127c40488b120f23a6c92786132542234c16088caa49f22f432f88b12a764d149c390a10aaa152c469939f1d3e51249188e891d0e3ddc17f924ea9d312ac45b80670962127c40488c51162459446190791d36570c9a584a51dde179c45e812b29d2486cae384e109be137426b85390cfa41d47f686111d46232c3898e1728da3944a9f4e1791a63fb41ee9237221a0af489a93fd201a3af46b590a129cd41d64628eef0956127c252934b2b86459446184b1101222c483c8e9b116e019c2f388bd025653a490d95c70cfa14e426b84dd268a41d446093610bf23f4c8958e1110923a8c74f88cb0e264b2a83ac8d3118a179c45e931722ca230c45893451012222477784ab093e1294536934b2b862e7c25890791d362c6445b8067025653a490d95c70a7232cc26b8a1f09c228dc33e852909ba137c2f585d920323a8c46590750e26385aae3c8d3118a22c42f388bd216649fc7ed880920f222dca24951911961c4c85c90212a7642847bb82f311961c4c41a93fd1ad63dea810d4492952443415e93fd1ad63dec86d8db3223d4e1ea9d8d4f8c7e4982a74c4b1101223144589165118641e4ae1934b26f6460477c8611258e230432c90f1225646aca7151658426409a8b4cfa90b454b1e46983dd29c5570eae188c4a697234c25588b7118a409c45890c71e36019c2528eef24fe137c26e95c32696486c258849f1012084c46190791d36179c45e812b0a72135c96388c128e617e48958e4d1ca23a8c465871329ba483489a8e73918617e49408e951c3239ca751c8b7007a426c97f921104c6436a963d0190962127c8138809118a22c48638f1b0bc2084c46190791d362e7c25588b70bce22f40958b1924fe14e465984d7143e138451b85d90a5214dc26e84df284e129453693172a32232c38992c711124d1483a8e178c1a4b2c70b87d71d3e384c89a92809c2f4b2c46594dd1c8a1ab435386af0dde1b8c74f88d91c26385c2818ea2a59739d473d8e44a58f3fb47ba5075982e232ca3b8bcf16d22b9c9518f4927d63b4c57995bb238656dc5ba8ad715de2c3c8e095b916e247548db91dd2a7a303c61288c5116241d468e953b1fa64984428864916fe191c89c8a53203e2c048f5902916123d1c8e58f591ea23d8cada95c11d9e302c5b6916d184240748f28c3d2062478476092c72b7e301c60e8c3929924b2c7b295b12b7a56cc7789169196e32d48b28d0f238d528672894dca2cb459480b94a0a697409c46288b1218e3c6c10985e724fe135c27084b1093e202446190791d3612ac45b88bd0256137426f942726f64604abe861110764d2ca3694e91ca23c0401e88cb106a53729a5cfed1ee9570e81388091162084c46184ab116e019c2528eef11aa234c77c885126f6224490d8611226a3af2813d0272ae6409c0828fcf2b86409c9a58d4f11aa0894461822d118217e47658105095622dc25284b1093e3bbc033955d212a41149408f8910d24e1c74d8fb321e23acc70c9021220e391c7438e511ad63a7c93090490aaa39ec73a909b1e2a22f48fc924cab8b4a8446555c3a04e4d2c6a788d5044a230c11688c10bf2202476581050962127c83c8e9b1f6643c475990211d0e3f3c46184a51dde4dec17391812afa20ec74f8fcb1c32425477392809a9f20248138105114a353c461885122ae3f3a6a7d027101204149a582211f9e23044528ecb0962127c8c091570c224d4c6e0ce9b21e25272813d34b118a409c17688b11b81531e90e919d018a3dea6e0c8c5218e544c7e75027a696231486384ab116e12942588eef1162544c78d85e100ce3f3c84a9083204e0b9c8c081fb1fda184441d88c32aba4a047bf8dc1298d409e7ed85e7036a04ac45e553fa356234c9f7953f24154c8611688c11cc2397c822549d908a44aa9d6d22b09b251ca9a5d34b11a5446688c93acab174464ac554f1a23253c29f5d3eb293955369f591192a9a4c82816d3eb20594a969f592a49e8f4fac7a351cda2324732963d119258d3afe88c8ebea3d355348f45163a7d6458a8b5d11922d54c7e9f5931f204d45b698f916ca2cf459c98f8d4e9e7b4c7c8b38f3cab834c7c5ac55bfa2322fd2aded54d18cd3b8e7718b109da73b4c56e55bb9dc62c4aadcd31f16b956de98f8b60ab6b44645fb553da2322fe2ad8d54d18d156ceaa68c6aab5b3b4c56d4f699fda49829a5d34b11623da4919534b9f963bbc252934b05da41bcad78105118a) (ReplayFast.packedGroup 6 0x305c51b85d70bca11a48fe95c3217e4ea42c48597098e132c262931d1dc62b3c5728b7f143a470cad6902f254656dc579916b1e922dd45868f3127d63fc48e08ad7236e56e457791dd16e22c24a9e901f1eb240a4ae091cb16da56d480e93bb2062578e76095beaabf03fca7688c5115222dcaaf95e3221a0d641a88357117a232c234924b2be33eecaf8524b80ce435ca2990112495578e07c810301fe53b445b8067118a3a8ca1595e32a1e0e741cf8399074206ac0da8e9b07063554808943511ae3abc00681771d423c54a8f80331a7e00d446588bd2bde42e493e95c3217e175c2f291f50982215c979555f81fe53b446288a9116e431c93e955f221a0d641a88357117a232c23491fd203657c6a8795e79d3642e4ae1501b9f7621ac86e90d720363df480895e6aabf03e408180ff29da22dc0338ea32a1e3a6caf181ab259e06d41c18d552abe455445e95e9a5b65174abf555fa18e03fca76955f1f5a0f0c465830f08d242e48d795c30b124d82aafc38320223abc0bb929d058244d4a4792791196570c42b91f4abc741248a48fd10786230418791aeabcb231445488b726f65794af1955f2142222c7dd95ecaabf0d5c4658359117a47f41a8910d05ce4dec03388a92abe35b46b395e92bd619fcaf78f9d209243baaf4c8a91f7657a4af790dcabc70b9c9bd88b700ce3a8ca87888b1d36428442b8eb32abe57847738d6d1ace06ac96781b521360e0c46590b92bde578c96d88c10bf243c4940912b02ee46ac8a955efa89219647c08fc325095796173937b118a22a445b90c72bca44341ac835106ae22f446591fd2bd63eecaf495eda1ba435c6f490a4abd722f4465846923fa543c4458e9b2172215c75994dd1dce1ab474f86010a964a0470c922aabd3019c7dd886b21ba435ca298f7d20220c1caf3c5f9229557966b888c5218e0b9c9bd88b700ce55e4751950f11163a6c85088571d66441c77395e103564b3c0da909b212e0e0c6c188cb1e4642e413b8ed7048e4b6caf1c8cb212247f47bf92810c0245968fa91651d3d578682491491fa20f0c4608307235d577e77784a5095622dc0339215018a5184a7283db05ee0ebc94195dd9256491aaebc4a51dde3f2caeb55db8eee222c7319108abb30c4c1e055d79186485406680c51ef5421e72990be9a8700cc6a15441834a5102802c359200a421a6dec39d052a0f0a8aac8bd1e023c5488e8d7b052a4552ae7c8c52b9a22a44599073204e12ac45b84a51dde019c90a95cf2ba636f449583ff040206bc877838302524524ae590a507860f64aeac30f250536f66de81fb035e43bc1bc838302524524ae590a507860f641879246aba73bbc25284ab116e019c90a80c528c23f3ca7283db05ee4dec44590a11b7a491c0fd83a7035d573e0338fbb1d460d2c8ff55cda0e6231425284ab1dde54ec85095cd10a2573c7ed9427264e3dac78d8539289219647c08f77075e0bf4a729387873e0e7445b8067039e452490a8d6b018643549f08f149fc7231486590c728920c2c7bb55cfab9a573c7f18fcf1eda432c2e09386ab9f3bbc25284ab116e019c90a953b2b9a21448509073204e2314ae78fcf29da040c07c90cb259a431ca248f81073a0e7c1cc9149035606d41c18d5520223f0ca1a88d71afe57469428d3f1e29573e03394311f763a8ca298f9307560c1c7e9914a9a873c046a18f14a8570f0c925c30f24954a5e85a9050ab9b230cae6953b2142231425588b7094a3bbc0339215018a4a5ca1393272abe3f3a94bc4ab116e019c461929706b20d2c1a888bd2b963f8c98d5297895622dc03388c32b9a54ec8509073093e12c481388c51d462224a1887771f9e3a6ca7680ff1eda432c8638dbd2636170445e92972afe131c26588c107ba50aa94bc8b7117a04ac935557f807a47e446590b9217d36f66de8383258d36f6ae58dbd2afd5736a9d9073093e12c444b884f21963a6c7599460a0e7234c46288d5115241cc7ed8f1b0cbe54fc4615073a0e6231446a88a928da573494b885129da455c7e755cdaa7e230a90ad2152129572e7c69343025243baae4c4d7225554fe25588b700ce129477782b9057a51848699215922a4852a36c83b0c22409c25588b71f76204c43790dd21ae019c0d5813328da230c32f8f7ca8db4f2415c831928c141ce46288d5115212c424f953b10a2213c4618e9b1d6641cc9939460a63712947778fcb2b2641ba828c8bd24de23a48285073a04e127c25888c511aa22a4a9d9073095622dc68e8bcf1ece3cfc962884d10a2230c5d0884f1d361294536930725863d249f58cb3263650c47778067242a03340628f7aa6873e3474e8379035d4c6e7698cf11f76203c40993df21ba435c58c95791196305c0bd8067268e310ca3b90a503563b8c1e4812b0266470c7e188bd15ca2da498d8f8d2b6e2b3457991671d722dd456b8b0d1d3e472457791c1268645ac58495b916fe3cc47ac8b711fe2570480f91b71a1e2db481491dd238e40748e5953d1eae40c4ada8ec12ace302cadf91e72b3541ce454953b109e1dfc29c8faf2a5e41cc7dd95409c2f460c1129042a3bf45847ac95c116da40748e891cb2b6a4714adf8ec12062477c5cf91e5268e3b3c8b6507587ba52a2810c1cb1d45547ea8f88b69d473eec40983c92292019c0d552c7826606aa815c8c1109e)) (q (ReplayFast.packedGroup 6 0x56ac8ab5461a04e41cc08284ab116e12c424f946111aa40847f58dbd1182574caf088c32a1e19642fc8e9b21e244ac7238fc9117a53a49fa912704ba232c8748ed7046208cc236957f1f8e3bac34694309f9304147f58fc91181578646a9073020a089412e55d3a0e60414a3088d51fd6230425588b7204e408425284b11dde019c7e7921526f650c4445952f0d0a4284ae9945f118643c4a3985f92bc20b04aae92cf240a414488d88bca8c341cc08284b1093e22a4a9d8851109e230c74d8eb328c141ce4699073093e12c481388c51ece2f3c68e84a514da12ac45b8eef2b9a184c3088b691a1e573ca9f910d06b20d2c1a88357200a3e7445e88cb16323f6c23480672af24854ae58c4328a653b407f95332272471ca7190c70cfe492c7dd90792bcd492e1a895ed2495538e07f94ed173e232c80c90cb1f1222cc74d90b919664eeaa29c4ab116e409ca9f834b2b9a184c7ce8fdb118a40141a880672b960d648868357119622f4234922b2b9e18447e7955d218e197c33f9449200a20eca2994e2aabb3bbc25284ab116e019c90a88cb08d212c424f955d1f124a048068e9b2172386442b9164a8a70d2c1a880672b963eec43790dd28a657b47be8307223d572646291ab07ba5124ae4954aaa7f3f2c83995cd2b9e54fc462544181f2040ca7688b7288236f446283191c8a0f041e18383032e0e7c80888d725d63c540198d41117a4a242ed8d6d24fa426e6d68f7aaa7f3bbc25292150c2212c4a9f909b2951574677784a5095622dc0339215096254fc83795d1213746ac1ee944911823e24a1455d185ce0b8c03382b9226a0c4c18293a707820f0c1c19149036a3dfc940927b2142540aaefd215019a55a2ae7d53f1185575e77784a5095622dc0339215019a55a2ae6d073204e231425284ab1dde573445495d72b9e3f6caef90052ba253b4995927d2a9619647e592151b5a4e1e07c89252baa4e1c7bd55d18962127caeb95df2b9e12942558eef2ba23f2c84d4efb9182196477d5483a3d63d1c7b14f17943a132c50f509b9026543c74d8eb320de4dec883888b1ad63f6c0e389250336063445e917f21363c5c91688cb0fb61f84a4155d1894a3bbc7e59214abbf573c7ed95d7118a57344549073204e12ac45b84a51dde019c0e381cf0382249490a88bd2bbe53b407c932b24fa552c32c88c11b5a4cb4886835106ae0eb47ce88cb1f024a0c824917f08d237a417d8d552462429485488d725d635f4ae8532d924a4cb4aea4dad9b5a36cca8155d5abaa0f2a996c0f9270e3deaaefd5cf038e22f477784a5095622dc0339215124a3f6caeb88c52b9a22a445990732bbe4cb41a883b91f3a5394306855522fe031c6b68d671efe4a0493d90c7214257ba996cfcf05ce4dec813849f0962231483995cd116622a4ae795df038e22f477784a5095622dc0339215124a3f6caeb932d1d363acc8838ee71e3e222c42b8f3921de426c84888cb217247f48b286010a9616c4917917d25023bf4863944921a93c7e45e88b7100221ac79c90ef2136424446590b922ca18042d8927aa65b3f3c81388c520e6573445988a92b9e577c77784a5095622dc0339215124a071c7ed95d710b2543c282912f100223041ee8f39265a0ebc78f80bb29c94cb645e83cb05420c1c465932d08d2579278fc8c107ba071c45e8eef094a12ac45b8067242a3f6c1d794e5213642449c388cb218e57967c4860d1c3648b279cc8bd209245241e592610542180479c88caab9f575c46295cd115241cc24f84b1204e12ac45b84a51dde573c40990052a1e3a6caf280ff020603e46de8fcb242a3c7c45e91551dae50d472288d6a86b22f4a768e9b286a23049b090f1028655fc7805435873e0f7411f9434a2ab40e418c83c2abd322f46de88b711ae0e7c1e48379070657a48aa4ed7917a00cc9354f1fa9da231480288b70bb649f4aa590c70cb250d48a49435073e23046de80f9020622dc72288d71e3e42d49f1c03302d9391606580c31ef53c7e2a880ff29da204ca878f1f06163ddc85082c11116232c85c846923fa3e6c34f90bf0fb6394c7ea8f850dd2172a87ac0bf21e9459646591fd22c95796258849f2bae573c409950f1d363acc81388c5200a57344549073095622dc2528eef00ce5104a308fcf242a4dec17582e7220e222c05d8d6d1ad6030c84d90972142215c78a88cb0d3e11b485c95e51c8a0de41c181971e464a249f188bd25b6446c9b053e38aa2176c8fe93e29e47454c1ec8e9ca7c73abc94491f502b64f8a722c8cb26f60f041e4941d05460a54183839f241a39148fb8f7711ae394c72885c70b860f74a2480331c3644aaaf2c8b7118a4014a20909b119635ac78a846d212e1a7c6b695e506f20e0c0cb8f2304ee3b5caaf88bd25b64d8488d9050aabf232c46285510bb647f4aaf83c3054a0c1c90691af1ca252faaafc8c5218e0e7c80882471d5e4a248fa813927c5579618983c0ab9f575c46295cd115241cc24f84b1204e129425588b71dde573c03392152bca3f3ca7680ff2abe0b044658ea3221a0d6445e84692be257b2751c0ff29da22dc751950f1d363a8485c9203217e11b423488bd025649aa901c067098e132c46083dd286a452490191a2a86b57541e151a380ce0e648a491a3286a4bf281dd0d720753a86210831907854eee8b388cb28ee) (ReplayFast.packedGroup 6 0x470cadb8b75239245ac2348c1715ca443480c88b700ce3eec400886b22ca4e7477f95ad15e62c348e095b916e247548db91dd2a7a457c94f81b125f62dfc80f9029239656d4ab38c3b1de63a7ca488c0b184230dc7b294d923b2310c78386ed253a481a97dc8c30cb24bea94fc35711960d6445e8469182e443480c8b9f11862f3c462904922923e747e8922b078a19fc5bf93910536407c6018c432052303c94f91cb184a56d461d937e9fc754ec9a2885922c957ae46290730426230ca3088d52032409c7b3913916d2459c5cf84ab116e019c58c8bcf1a3a129453684b1093e3bbc7a695eb2a1e3a6c78b8fe3116632cc68791c728f23eb4a7680ff020603e406e82c1146e29444658c17254647ac85c94771e923d1c9f58f4f1da62bd4add91c32b6e2dd48e4916b1e62354c1bc819107060e2457f8c4323762c348b291fd08d24eec8e094012b8642fc93e954b2b7254ac26384cb218e2dc49d594b116fe47547a891b723ba54f488c922715c9354e46594772172305c6de901916322f3c45b83c9036250741cf8d530d3e421c76b8f632bd206045805087919611a48438f849f5b231445982131186543c74d88b728c223547a68fad119642e4a36837903220e0caa6885722ca22f496d88c126c238447e986590bf243c488d8e7522563c04728846d29b955361c48c4307060de4461950f118a518446a8fad119642e468e8f672272343c8e38e9b116e019c58c888b26f6486caa688bd25b6359c460936107863f4c32c85f921e2480488d82a520463bec895846d1ca24b2ca6e855f25824a52aa6d21b119642e474d88d511862314536916523fa5004aa68ae51ace575c46093610b0a3f4aaebc3c311aa0f74aeb83091b66491a6b3c3a70642539489a8423085235b46b3912f21155536465846915fe51dc60b947919663c5c4618b69118a55341e182a529d62304a9586590bf243c49058e51225553ae5e78b9f22ce2bfc77191c32b6e2dd48e4916b1e624a7c80c88c5275656b45798b0d238256e45b891d5236e4774a9e8c0f184a30ec8ed94d923b230dc6108c0b2b6a472c814901f16fe44d4897554d996640645cf8bcf118a0e9c19094e5057a0b1c89a84230852527c6b68a3714a644bc6d0954d11824ddc567546d9186543c462946111aa22cc7d688cb217236f445b806707820f240d8941d05460e541cf946d10ae4594a7588bd1d6e4b6c80888c11afe3f4c73a93fca8db2314461946111aa0f241cf83c1054622cc7d688cb283a22dc03381b12a1e3a6c85c8dbd11164dec90d90f528da354c76b869f22ca11a47c285b71ca643caa95c8c126c2160c7e950f3858e44d485f868124f13eb645b80671f5a0a849ef90f32a3e376c1cc83832a553f8e258849f20e6084c46195eb2a1e3a6c81384ab116e2314a3088d51e9a019c2528eef2a7650c49a290a10582232c8b290b91fc63b5c90d90f528da0de41c192db118238447e986590bf24b348788e7b1cea13748958e51249951b66de83c1079206c4151839f232957ae8138d47063257aa8b2c8cb1d3642e48b255898626486aaf5d027118a41cc10988c328c223547dd83c9072a12ac45b8f4d00ce06c46c291fb18864f7c60b88cb1a8e0a8c400880f1b7a40647b3913916d2459c5cf8b19179e34742528a6d0962127c7778d0f238e57ac459886b196653ac75a8eff2b12575c4608b7d28da3f4ca448659205e2b9c79095ad28be45ac5798e9f14a256eca4892c323863cc47a495b7253e4fac5ba8ad71fe22bbc8db8b0f23ba4704a9e95b9181e2dc4612901f187640a48ed91cb29b256d487f55d785460f741898f7b243602ec0638d6d1ace030c89790a320b551b646288c11fa619647d4858f28e6135c93e55899dfe409c46290730426230ca3088d51a3a3d9c89c8d0f238e51e460b88cb20322da48b38b9f095622dc0338b19179e12945368eef117a2b949ce95ad15e656ec8e195b716ea47248b5831324361414ab5912f25862dfc7a48ff127d646dc56b958923ba2bbc8e0953d2b72457c5b8929f203e40a48e595b52ace471461d95bf23b63b04a6c903123b2407461b8b6d184257046058f5929222c2499c8b00aabb47ac7a354eb91963a6c85c8e1107ba459496d92371b920c4c6a990f5243545968b288caabd72314a3088d5072a232c15182a5094a12c424f84ab1dde54ec85088591d3642e470895eb07ba3ddc18394eb22cb11a48b291778a9645daaf5cd85119623142558eef218e109493f84dd0482354c34f920d0d5a3a7c75790111b9248da708c8c126c23f4c2fc8e111df63a7aa30c8a910a254ea839c8d320e6041425588b7094a12c424f8eef28c244341ac834b06a20d5c45e88cb08d2072c91a825d200a3b2c0338fcf2b9648549bd82e7118657ac30986112aba48aaaf5c34b06b222f48868357119611a40e5900500ce0d44ae588c31d9647f4af58fbb10023e4c7e98f9d245623043459186a8c341cc0e59073020a48d48139073020a12ac45b94610c2220eca3688d51fd62304aeb95df1186196492c8fb3295241448d593d49f6723044618659094a12c47778fcb1f524854a2f8fb2abbf12947778fcb2bbd575e46a95d72ba2230aa36d4610c2241cc082946d2b5540ae45488c10cce40aca6a8dc0ab5722a425588b7094a12c424f8eef00ce3f3c90a82e305ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ac7f88f47236e3d3c8ee8aef2a7a2c3c8e095b916e247bc621958b28f2471c89c88a91df2432cac4d5891a8d562e5e78b7d203e40a48e595b516d2459c817916b22be230457388c523be562c9dc8f51219e3f8c2be8acca3df0a6c7d1548395fe4ea40c88fad227f50748098271248540ae7e88eff19662b9c53688c1222a234c45e8359296e28dc9518f4927d63b4c57995bb118a19645be9019179e3d9c8b38d0f1a3a52348158b0d22723d7c8e395b728f22dd47f891d322d6084c5cf8f8924b246dc528948923ba47ac56b953d1e8e2bbc7a88b091d9e3d747ad95b92b822dc45b6901f203a40a481891cb1d8256d4adf8c111e6e4714621829b1f453bee46988bd06b2543c460937f19662b9c5369115296e28dc9518f4927d63b4c57995bb118a19645be9019179e3d9c5b491671a1e20ec71a8eb326c2131c77d912b1fc646ac4228e51161a44e46018f5f057a0b048e395b72b46232c60b947916ea47ac7f88f4723a63d3c8b58aef1e6244fc58c8213173e520a9bfc8c511664e227f1cb0126722bfa89fc8d30582305c15e88c50cb22f3c5b4883b291a3f5458480671eba56e45b8901f239e4774a9e913f173e499c92c928110d2522474f8ee71ffa432c9c492cd1ea215e42bb85df243632cc294931905d6310c88c513f83ee24440fc8f77060a0c2c89f4fd18426230aacec8cb182e4534ace51658eb21c443d7539b8a724e6a9c1cf591d8257049c1550f91a60f74a5451778582234aa77c8cb182e51dca77551786b2545aaf5c8d320e60864af555a394a63b9c52855eba04e3d9c8398d1d0962127c4628bcf2bd63f6cad18b190312071c1098aff117a2b945b488c3173e3b8c8b3946122ee470c46a91392b6e40645ba91c922d6543c4078801273a56b45798b0d238256e45b891d5236e4774a9e8eb71966459477f8d0f238e0b0474f88bd1196305c23491f52922457c9188c0f1d123ea46128b7f1876407c7799029239656d46058c21186e3d94a6c91d918863c1c3769208a2cb0b048b24eb7918a22cc7f7550f918a41cc10988c32bd6071c45e84ab116e019c25284b1093e3bbca878eb71fa23a6c461910d06ae232c7f1916508d242e442b937e9fa3409c83995a304263bbc255849f096222dc03395eb038e22f458c818915fe2b947ed84a51fa2183416088c51186518446a8d1d1ece44e468791c728f254bc75b950f1d363c5c6598bcf173e2da48b38ee3238656dc5ba91c922d6406453688cb182e3f8c8b28469217251dca0088571e62222c8f794ed01fe037493e8a372b86294432c92a30b0647ac5bf8f49159e3d1c7f893eb2b5a3d4456b91b715e62bc48ee8b0d2a7a446462186eb0de2421a8f7c8c5243647bc3409135201947be5e78b9f22ce3b8c8e195b716ea47248b58c17119651dc798940108d232cc80c88c3118a49f432c8b7f1fe246dc8ee953d181e309461d8ef323de310c8ed94d923b230dc6108c0b2b6a472c814901f16e256e48e08b0d15e656b4567858326fd3f461608bcf20e6568c1098b9f16d22c64af5818915fe3b8c8e195b716ea23144618fd116fe3fc48db91dd2a7a518446a88c107ba49848138d1d1ece44e468791c728f212ac24f84b1116e019c0e388bd2a5e3adca878e9b1e2e32cc80c8ae5124a3f6c2528a6d1196305c7f1916508d242e4a3b940110ae303c4458c2518764dc4aec94ed01fe4cac93e90bf2baa197432d84c50742495486486e50dc2483aaecca6d11862e7c80c8cb31e2e51e460b88cb28ee2f3c77191c32b6e2dd47f891b723ba54f46078c2518764dc423488c51dde486caec84d721e557665e791671dc6470cadb8b75239245ac7f891b723ba54f460b915f119651dc6078c2518763bcc659927d0c7a294c9618f4927d63b4c5798b0d238256e45b8901f2052472cada8c0b184230dc7b294d923b2310c8f7c6eb0de20b1c8435371979e459c77191c32b6e2dd48e4916b1fe246dc8ee953d22be303c6128ef30c8a18ec529927d258613847a48a3727d647ac7698f4715e63d3c5868aef23822c24adc8f5916e2570480f8b6d205240748e590312b6a3b0460595bf2b3b3084ace4eb7aa1e4dec445885705824592ad1d5eb033a41ca9dccae7117a2c247ac95c116da475c9dc90292062472c76095b52b7e568a6a9c3dd06163ddaaf5d02720e612c424f95eb1aa63adc46285db10264dc446a900505821544409950f22ca204c42b85a923de222c37281a924aa0e841e44eb7abd6204c6a9950f204e41cc10981a70962127c74d84a509563bbc462937111aa22f480288b71d6e46ec82890cd035254c28ddc8c12376156c7e94eb7918a4dc446a88bd200a36f445b8eb7026257648dd83dd20a248dc09f8dc51b920f0418c921b21ea40928ddc8c11c2219642fc9258abb3231480281a92bb154be3bf952e9aa741cc10988c29f5b0a6ca225483a5863d249f58f1728ee520a6a1c8bd1a8622da94fcf592b8157ae46290271ece41cc68e84ab116e1294258849f1dde019c10988c328c2235489c95eb221a0d641ab88bd119611a47f18d0f238e4a7ca878e9b22ca42e442b888b26f64dfe9bf94ed01fe570a9bfc8cb29ba1abc3538e531186486c16390f32b8616cc2d685370a52236294fc8c306b222f48bb88c5116632cc5e78b9f16d2459c58c835106ae232c8fe93a91dc6) (ReplayFast.packedGroup 6 0x38647e8907305da409c25588b7094a3bbca6383c907820e5481c951724ca451c7f69528a28f231420c92d9259a230496d914724d54996176831920dd545e83990271c325624a6384ab116e21f4a8b9529879e54a470855179c325624a8b88bca98f230c45e9073118a12ac45b837f06ea54744608659298e4b3426b926522364142a63c4ab116e41cc1bf83752a3a21f4708551da1ca4b6aa8bc8c520e621f4a8b8e10ab1322f40e39588a33b4cac4549560ab13234c81390731c323f4425584a51dde5624824919d1b7a0fdc45e82ed116e10641e483c1079e0e541cf82a32a3a531c07c92f9280a3f1aa63c2ed298d547690a80bd2a3946761ba837f1b7a22f445b8eef233a040c07c956900b64be4936803311ae0e7c18c83c2ab130fdc462926110fa543c8ce88c129da040c8659501218e5624a154e199fa241cc1769027118a12942558eef1c324c6c2ed8fcb1152430c90a906f11a649f48638e1f118617e4aa58dad270e51044694e1f91a60fdc15e95609c333f448399027095622dc2528eef1c32230c2fc88bd038e234c4608e1f079e1054a94c8bd20a254a41e44e1f91820f7491b4e199c32387aab4d215019a55a28cec2ed243a4674ab44e19882a3862a6ec19f218653ea70cc8bd05da071c45b83c907820a8cac4806720dd562645e88b720720e7c6de80f900ce547270fc3f705da0e1c20c551da42a350c06488d69d673acca8e8e9a9fa3087c8394e11918a49842ad88c30962127c460865924b23e5c708885924ce16e493e84d71d0f44ac74394729c23384474d55eb90b23b62839d073043257ac469883b0c22184c8399027095622dc4628fd111aa22a4033821311863af4a99865f10a2137c26e85370a5252ec78d8dfd1c3e5624886835906ae48ac4658e1929ba39fc6fb8e2cab13231445488c30cbe3c6c7ed953329da3af446984a51dde0ae415e91352b12533aa6ac84f29a93f4646290272bd6234c6878b69107618443099073094a29b425588b70962127c7e8902b118244448bb8213118619647839391221a0d641a883571f3a2b949d688cb182e175c2f285872a1a3a6c87890b9294244aa9c8d5eb1fa240ac83991770426230c78388c116fa23148138b69107618443098fed095622dc25284b1093e3bbc9c8913f1f113c1e46288c10cb220ec40088791f523c1c9664f89842623144618859225e399432c8f8914a21ddc77f88d31e9a4dfc6598b9f1632444488a9019179e3d9c6878d1d14da41e473088a923965606ac09138a27f0b044694e6195ca230c4628859225e13f47328e610cb2499c6fe8f890eee019c8888a6d119644fc93e93951f3653b429b8e83221e486c387925b05d61af4921513f982e232c3bb88c51fb6175c2f2950d1f5a0e0c89f51cbab5a4b0c7a493eb15ae2bd4add91c32b6e2dd47f891b723ba54f48b3902f22d6234ca5b81c723de28dc62191eb1e8e3d445788b0f238256e45b8901f2052472cada8c111e6e4714adf8ec1206240745b695c11eb22c2457f9483032255029c8c8c1118619644698e9b21e2530c8958fa91c8e393472888571d2a499c6fe82c1058e523c7418e97119642fc29b8529221e1c3c92d5177a05623047e888c52bd620ec30885db22ee230c32c925924fa3ea4783c4d728e545de1099072a0573f4480c8bcf118a409caf588d31ece2da48b38d0f1076184430990731a3a129453684ab116e12c424f8eef07ba40ac58c80670426230c5cf950f221a0d641a883571f3a2b949d493ab1196305c7ed85d70bca3b8cad6846923862bcc91595b7161a2dd48e091c92b7245ac5b891d5236e4774a9e915f22ee3bfc3bb88592a1a200443c8fa916fe407c81491cb2b6a559c61d8ef31e0e476c9c88c0b184230dc8ec8fe1196653648e391392a66197c26f95c69fc3232c46285390e221d648b295331c56482c7f08e8927b240229c8c8c318063004a488df727221aac74f865d11b23864280927a9e0f3eec6218f070dda0a6c90483c51d12524aa86c8c310b23bfc5e78b9f22ce2c649d48ee3238656dc5ba91c922d656b45798b0d238256e45b891d5236e4774a9e915f1fb640644628f671a3a41e4a8688a90cfe32cc89c8f891efa499c80691c714a237f427e92c3229a3d2460793eb184a2b5c61d8aef1de62c247ac95c116da475c81491cb2b6a302c6108c371eca53648ec8c4305360e241e2914929fd45de4658469118a234c687883b1d3642e4a6e82c722ee570c400886f0cfa4e428bbcc17179e2e7c77191c32b6e2dd4ad68af3161a4704adc8b7123aa46dc8ee953d119651dc6078c251e2e3acc8b391c922d6457c1ee88c514da0af416395a3146e4b0c8f58f491e8e4fac7a78f5115de458476791771eb245b481495c116de478c8e590312b6a3b0460595bf29c1562e1c491faa9c340647b38d1d299e44e48e394ef196614e4459950d061a38aca7054cf918622a432f88511d7a432c8ab94cea2ef407c8eb8b7f16da4444ae08f5122c23d62815d5eb11a62314802950e9df7472cada4fd1a0322f3c46290272bd6234c7b38d0f16d220ec308861320e634742528a6d095622dc258849f1dde22f45738359296e28dca8788c116fa44547e892a30cb23d249f58ed315e656ec9bf8cb31df63a6c77f877720562c6403381c70426470c8bb8b9f1f1256dc60b8a5116ea)) (q (ReplayFast.packedGroup 6 0x3c948508daf07ae4aa4793531b91820f7490d94e521ea43540a794cca4c322f446688c51fb64e6c802855105364d2c46a82eb116e01a46c294ed01fe49829cdd39b118936b646a88c107ba231445895af1e36486c6d6931aa6974d2c4624d8591820f7490d93e729c937364628eef0956127c25884a520e6435c6e68d85116222dc466806905d65444a99865f10a253b426f84dd0a723c6ca60921b0bce22f4095907d1c8a364ca2f8e9b108a4dd487e8e4b1052209c9054d93895622dc83988cd00d223144588f1b0bce0bac14d908ca9bf0df41c792daa32b22dc0958069243643d48ca94df04fe06c2846c8bd118222dc09594d729560d64a8e54ab919a0e3c13590aa9c8b39142fc91352955391687a88b7117a04ac03488c107ba46b49f394e5053a0a4c722910d06aa42346c9826d03624bd46a85511a0e6233417588c51dde12ac24f84b1094a435c6e68d85116222dc03488d52a22179c75b8f1b1ede512432c921b05364dfe9f394e4aa23235483988cd05d63bbc255849f0962129486b8dcd1b0a22dc03488bd025641f4465951126fe1c6c3ac88c107ba54249388fe50622535a938d10d117a230483e88b72b2e47e49d08159240e3c341368d8124e154261ee9509246d544645e83592a21465687a91949b27230445b812b06fa09fc74e90cd1b2649c2a6bc8cd06fa535aa88ceef095622dc83988cd00d222f46e6812b20fa232c462849f0962129486b8d8511622354175951129da137c26e84d72982486c87a8d6d054a0a741498e45118219642fc945f28e644ac74d8e4d1ca2482c90691351ce5391645e926f1c8a42d26b6c2eb21ea22dc03488bd025641f446288b10642539415e82fb1ada35ac06190971e2a09b401b90af0cb237ec78d50af91820f7485a8da0aa2322f409588c5119a3dac966927f118251246ad912724de1d7415e90bf0272519ca8881b1215e0c6490d8dad27ce3dea857c8cd243242ac6f590ae9b0b233445b80691b0a0e2446282eb1f5a55dc14d93df243242ac10983c52226232c6f1826d1d3a3abc09481b11f8605dc6be94dd11aa54cc32f885129da49e489a921aa9bb0bac46294dd29da486cad491350cb217e494054ddab524a1646286590bf24b34933886b10b2215c91f8e9b21e23ea474f88490c7156a646083dd1e1936161c494131179373686b88c5095622dc83988cd00d212947778dcd1162178478d8f6f1ffa197ca2482eb243636b498dd3e71ef537368398dcd11994d2e454900e9b9b2314802838923f53f3e45e88c5200a41cc8f788cca15f09aca8e50d7918612ac45b9073119a3bbc25282eb21ae42bc06680c51ef5435e10988c2a4c323041ee94a9253a0af4a479261217e519c84752eb916256ba760cecf1d8245b4adf91e5181a478497553f1915a4fc2a07d40f221155ce46a837f06ea3c8a9b6c8d5114e4db2839d0732ae6435a891cfdb1ed53f46094817521dd4a2e46190d325154be697c94249d330adc74c508180ce4202975cc2725d53cd61ce8295079546c645b91b11e6a003c00988d6a5d73afc61194f1204f30f48135571aae222da7a0c8b725863d045298a511e6a030497554ef9196559c67890171eae30348e294ef1fa1409e77994caa6e7254c93e528ba33e35f4945556b94a2568cab593729fa33bfc74d50d7a1ae23147e888d5115241cc81384ab116e3bbc176912300ce087c1c38fcf21864c9ca9988c323fe37349a550d7918a3f4446a88a920e6409c25588b7094a3bbc17690d72636019c1c38fcf2186485408180f9264e432ca99950121ba06ac1e483c1218e230c4608d551b0a07fc1008133052a0c3cae584191f86234c46b95a907ce0294942531b91a6231483982ed1fa2235445490d7263622f477794dd118a41cc1768fd111aa22a486b931b117a409c25588b7094a12c424f8eef24f60f041518295293a230ca99885129da4b646a4921d21ea10647f68ed91d364a5c8dd549d85da2314454949d11825404a7692d908323fb41e88eb32681527645e9051027e0514a4e80f9216a3f1c0649214a93b41bc90e80bd1f8d49ee86b907305da23147e888d5115212ac45b84a50962127c777837f06ea547446095010cce53b426b921d24f6230ca2f85f9293a3a6a93dc0cd018a3dea86bc21f20e53f467e8910d20e6409c46284ab116e1294258849f1dde0bb48918067043e0e1c7e790c3242a420407f88bd21ae3f6c993886d11a60d2c1a883571f3a232c306855522fe11a47c688c31efe49ec28295e6a1af2314891821f00ce0e1c84088bd05da06ac86e90d71b8645249c68e0b061e232c8fe93ff11a649fcaf690c708320fa421b53ff870e087c03381ab2292370c86b90dd10da22a49ff88d303f657b497d914aa24740144694d799aee35e48914fd1a0e6409c25584a51dde0bb47e8821f1f9e234c963c8c5116e087c1c392c700ce430c7ed927d265648548ce88c32a66552c32c8dad26594b1e03392c7207546761c3821f05da0fdc20c83cf07a240ec8ce9326a103071c8404fd1a0e60bb47e88e19298e4c6c2a8887d24c1531e46988bd1fa241cc4628eef298e53744628e192b12230ca638fdb2b9222f47e8907305da1294777887d10da22a491b840f1c22516ca8b921d29da4cac6a9551787a20f3c773912f201a431c6d6952128fd531eac488c3117a) (ReplayFast.packedGroup 6 0x20044078e9ea437487447d921a9a872b3c99e8acc9e933d249f55591901254ba7a8cc2d23bd5576aae8f50a00f4a7c5b65463a996518c74d55a7917a00e4ad35041917a410448d90069aab0e3c1be90cc9b0722f4820926b025a43326c7c34f06aa35c69fc93a4a5631ab49054f2f8cee3cbc9588678a4c32314333927ea87b061474e4fd180ce3f428b4d1f522d141ee9f58f491e9629b4777d3af23d547668ec95b0a0e73d1c7a84edf91a63b7c25588b720e6233403484a51dde41ec10c8edf9dbe50f493088c5218e12ac45b9073119a01a42528eef24fe3c6ca1395130a7242f42f085e7117a0bac109812b243635c46c781b11b063554ac882691186233445e88b700d204ac6a1941105d6486c8ca88d5119a0bac45b80691b3a369484685f9274d504645b812b05d601a4a089195853a4652a08c8b7282200dc7524d8fa0e60e2446651958526465276fd43d11622312a1ed43d24c2231486384ab116e41cc4668069094a12c424f8eef24fe509ca89853905d60a6ca60921b1b3a0c846b88edf0712231486390df078a363c6c4842911aa09148a2824b255e0c02a1ed261118a431c25588b720e6233403484a51dde50f485e932b24fa55dc2ed8fcea87b41cc46688c511660a6c17588a911aa498486384ab116e01a425284b1093e3bbca1e88bd26e6084c1c4934d2956230c855933521be232c1368d9129da137c343921b1ffe44d421483cb221a3e748c99231249a18342aa8e89298a40326c8c8c307120a6c17588c5116e01a499583c5085210946c48d91229240447ff81b11d5e35bc0818d771ab205dc6be8d7f11ae4a1478a8d3f20b54dce45e829b118a431c80285db24fa53b47ff8429033a0f0aa1ed073119a0a6c1ac8fa2a25b44b446150bda9da42f283dc10528a142f6175906eaadf2dfc3178b7ca4c34984839956f1199530e88d94c2a823486c87a88b70642539417d8d6b299a00cc78a50d7909e223a6cccd99246d49869309073119a435c46284ab116e01a42528eef2822087c85e90c320f622f4462943d24fa4dcc32c88d51fea230aa1ecfdb0bce50f283dc391043e4202a08d26120e6233486b82f1118a12ac45b8069094a3bbca08907b119654d42a885db1d6e4e547cd856723ea3da493e94ed2982486c89a8e949ed345d432c861f11863da410b84189d6f23142ed88cd116e3adc80092eb042e230c4588ffcaa6b41cc46688c5117a54d429c9053282622cca7d5535917a12ac45b9073119a12947779001043e4baa800c8cd05e2231445b806928260a6c7ed907f200253b49b9927d22ea196446182172ac254d2800c8cd116e01a414d90ab04d6400490c8d911bc641fca0981d30386486c6d2832121ea355c7bd8da3223a235c6b580331e2a4a446ea8ddea823435c83983851199414e82988c4a5d7231497594109d6f22dc75b81c72ab13ade46285db1d6d498677784ab094a41cc86b92611fb6233478688d526e642f2786cf0d1dde12ac24f84b1094a41cc86b94f324c23f6c46688c52b5e42f47b788b1116e233403482f1072241ec46584691fb642f49b9821f2a6a23041ee829b20fe52aca9092c7221a0eb47ce90a524624a0c8bf90a91afa3682963d2c7217956be46083dd29e649847ed88cd05e2231445b80690aa256bc14d8385200a0f2c855948f072a09ac91790a9246e42b47b44f0d9dde12ac252907321ae49847ed88cd1e1a23549b990bc9e1b3f6c17888b700d23c349b990bca9e749847ed88cd29e623549b990bca9cf364485a55038a724fc29b9c8c529da4dcc7b754f3917a498446682f1118a22dc03494f31e1a22ac99390bc9e1b23041ee8fdb116e3c3491b82bd2a06504490d840d27ce539aa81d4ed2a0649f2786c8c107ba22dc0ab815f02ba3c348198f15242235a46c0826921b63f949d0550391820f74a2d923706163f94a8183f528fd53ce46083dd117a2334a79829b06b20e1483f921921564004893945b246e09ac81c947f219a489c75a8db1200e519c90d94ed2afd498646688c5116e01a49308dcd287a179c46682f100d2087c1c8919b20f65712ad7d55b0582232aa1ed1bd05360e14802821f2879373617888c5116e01a46e695590bce56bc6d65261919a0bc446288b700d222f46e695592b5e235493090538a72414aad7c8c50bc222acad78f1b29824bb2aacc21f02564682930c8bd116e233446083dd1b9a0bc446280691162498491b834f2ab256bc14d8d84aab30bc410f83912ab21062930c8c5116201a420b84152822420c7b74dcd86b246f286bc8c5095622dc83988cd00d2129477790d71b9a3f6c9a588d505d6071c45e92610cb217e493e8f1b2b9253b426e94c124360a6c16088cb226a44bc74a90a110d63e041d490ab04d609b48a9923f1d5e3c72930ceef0956129483990d71b9a23344628fdb27360bac9a588d5116e01a446083dd24c222c4993921b05364dfa930d0d71b9a3f6c9a588d511820f7477784ab094a41cc0e388bd2736233417588b700d212c414d9261071252ac90c907f266a4c6c886834b075a3e7491892831f0241242aa937721b6379c86a8e9d242a076c00a818925114c6e25284ab11aa22dc83988cd00d20a6c175838920fe52ac90c81cf03823bbc1e58f35072a404498d95951eed3c9650e9467143d3dde46a88c107ba48dca54830b1eee))) (q (q (ReplayFast.packedGroup 6 0x4cec8748295054608a489b4f43a18e074412e500f917e4bc42ac88b70582232c15c90f7116246046a790bd1016178478d900f1ffa3d0c7fb90c727ce560c84a53e7a7ce426a978c8bf21ee3b7c90f50f78bc222c47b688bf21ee22f42a8918f917a0b04a47918f119543de87b92f1117e0b1c97b935f06b23fb47359236a6bf0b1c9af88b89cd751248d5860f0aa2412441d88b11cd6556c83a93d6aab74f540e8926ea5ef22fc45c8edf25e20d6441d8fed246e46ac89e92590c02230483a92f6a1ef22fc16088cb21ee556c16388b8a1ef22c42f092f11ffa230480788d506b2543aa28c0671c074ff472cc2e3019a48929fec0671b2a513a950c8bf1dbe43e4890944f08ba4a82978c5e111623db46a7cd4f058e22e26a7c8c326bf4a7485e880b117e0b0416382b9057a232c87c90d32ab63c5484ad095244a4dec9bc82eb05c64d7c950cd95116d42f6469880b116222fc10f8219033a084c46190bd0aa2156445b92a1112222f42f088bf1e3618fc92f83591dbe569c45c52a1917e42f42a892a1117942f610988c30432087c40585e1116242f44488d4f1e3542f616088cb254222f4a47918ea54322c410c85e10426230c7fe88c1201e23541ac950ea94b104ca525129a252230288fc8bf11823ff432c821d042239ac74f8e8721e221648978e5b11194f5e46a885127ad3eae7d588c09afb22fc8a48edf11a6232c6be9191057243e488f88bd1d5e179c23487e32542488c824852d217a425483792f1119a4ff488350f9919622fc76f8ee500de019c46688b710121c4c22e869d21f244848fb8f9f241a39643c38e02a23f232c15c91911e2a447ca28909520de44344669379220e43dc6b588b70256547a88fc2b923220af445f8edf11623c54a28909520de2334869937b23024d341768305220e2024461883b107a52a48508ead223e3be483c957d2356235474d950f26c223049e0936327b647e48204f15917e3b7c458852d2266488ca0190e51ea9558642c912e9aff43c46bf91a69ff73feca518f1b218e55844615285a42635fe4a490929afb0b1c4695539aa723c026b7c06f06fa06aa8d7d1af11813abe45e855308c2463a8a4c8b9058e234a740ce811d3d447ea24911ea98b1e1ca354d919c1a230a731ce6321d53f3e1db90809be3071c6f8535f919a120c9af54d18f0e12b49644ddd9bba22f446992db29a22334a3088d5072a3f3c8d7553982ae54e26eecddd25b553e60f394f8a31f463c45e534d85d62334458880922ad463e3f1918ea6e70b04469559d9002203ca2a53059196559c8f38c17181a47146109305187a56727e7c309078555de7dd83c8a4fb0b04469532b838a3faa813d5e3204d4abe9af88b6a97347e401e94b8a7fb4fec84b52e1838e4b829f5cf6b1ecf4b6420c5581ab023d9a6dfcdbf1ecd44e689c8f669e7f3cfc7b355b98c5a52029f0c3c327c20f027ebc8510cbe3f5aadbc3cb124a0f0aadac80120f14f861c190109eab506c7aa8ff69b0f49bc9358d8727c152e6a5c88b6aa7b2c34add528d95ae3b4aa1ec8571115566e60790292062309477d95e323ce302cacd548596022bfca42943ca653376499492229e87512478d54f185e20e1420c52a78bc24a9a75fcebf29e13aa632d85a51d5140268fc9222a8e311749115581ab0223529f6d2c32546294c52880d127d94e0e57288bd161245849c1947120e54e7e9cf88bca1fb417c42690fca57b03f412e539fa73e4af26eecde11bba0f226edcddb1ae5577646a90112bba402294dd29b118953e646183e307c2434ca7c8f4325194a6e2ed8feea5a34b4494d51c39f86416a7afcf8d21dd46fe7f6910d246d47a68f491beab7756ec7af4ee39dc6470aad9d5bb23853b4e7698af49e9f3b4c57955adab5a2bca7a3cf471e9d3d967b295b29d8b3b14a9e4ec39d8656d27afcf5f2b6d470e8e195b69ebb3d74adc51c1a38256e27a5cf4b27d541ae83588c2a60303349805447a356511aa8fd51f27f942f629690bcabb7576c4664fdf9c5e3f7a9e8c80727a1528ea5188c4ab8357044625451a8a222ea92cd16f117d4f6e71b93daa8d71d5ca3553d39b6a4f4a735ce6b24b14ec622d93b0a66353b49985145a092157a6c4c2a50e394e9e7ed85f0a11b3f6c2f74eed9dda22e290dd21b1175485690a88baa747201c9d14d5b9fb6356a9f7d3ef11a546be8d788d49d4f08f47535513a18e544a6e5c78d1b954e0e580818315fd528e32c8f1aa1cb179c45e85e11fb647e49d8926b202a22dc0339538a00f40748b09006ab2f2db457791b8a63b3bfc98e54bd994e52f465455c18a5a49fa7adcf5b2b8149167d79244a8a301bca2854d3909e534a96ed3772455465679d8e9f232a3d5a99ed41120f1476e8ed95b2a3bb4774a9e5269917a49a4890933d25b94c767f3931ca04f30346038c0f184e308460e90269fbb3f74acb93a121c93bb6890895121254f3e46090cd279e3a72760d0a1233d3c5e50e8a1f1e2e12fc74d4d9d9b3a3b028d9c6670d2d37b68398ecea20344046f691b2ab7f2bbcadf4ef38bc2540a8f3d1e71de63bb461d5463a58a518aadecee5215556c69869120a3732c2494f54c99d7e53c46118c39186653248dc95b12b7a528a7fdcffb11893f9e2628fe69d83230c5cf8fe320623b02adfd5bf16124e0a6ced00720394656a0091c4a823) (ReplayFast.packedGroup 6 0xd64a5452279182431c45f88b91dbe4a747ed867d24264c447bc9467116e4054913813f1fca0c2417d82fd05e6436c7528d952849357e80183bb2436357ca7253cb917e3abc82985f911820d64a874fe791723f9c22c9120a17b42f445c4eafa53a22fc16082c7117243e482988b111aa197c428934d1d5e4f2c45e85e71e36506c10c9151076e51f29e5d3cb117e0b1c45c8edf21c6439c92f50e39d5e41249e5905311aa21449a68d4f253a0b0416388b921f222c44038891043e3e7c0e383b70355439e829929d058e0b0446588d50cbe21449e590e71162417c833910321c6393476d88090ffa233474f94b30fae50dc9e7821f04324e049a58e3b106249029e7c809119a414c46a8851269a0b1c45c82c111964a7478a92e8a86f22fc82985f90c063abc82493cb11aa0b046a788b11cae3a6c9c08eb5043e46847bd8d7d284e357a76dc8d520a622fc94e82c7058222e487c8851269a4f2c45888911126087c72b8f9f0f0e0a6c46650e7917e22e476f860124bd3abe9e588bf058e22e476f921ea79722fc82988d510a24d3432f929d05820b1c45c90f911960af415c88b1107620f49e5860f1d5e439c76d905f22060d64a544edb91824ab47098f21108a195c10990d31e8a4892757c8d51a9e22c445f88bd1d5e179c76d88b71e36440c10c94372951439e45f93cb10763fb482988d510a24d3432f929d05820b1c45c90f911960af415c88b12ac63c8482f835921cd558e45c82132ac54f2e45f82c7117220ec7f6905311aa214432f8edf1162463c8b7913d1182180482f835921cd4cae10c932aa7fb055c9d0817f0361395e46a88510cbe22c4300860320be419c72b90e2a0a7353c45888bf1186084c82988090ffa201c466806f27fa4c9ca8980ff1d1e46949e588b9117a4124096812527f23b7c89e8eb91c1a3a7c46985fb279d4ff68298809119a0bac03788c311a64a7410988bf058e0b0415c82bd1172232c8698edf244a14b4911948f27fa22f2829c8c3042622c445f88d320a653b47b680ff1d1e22e445e8edf05824a74465940321ca488a942d2851171546645e812b2a31414e45f905311a6230c10994fd0c26452483688bd0aa622dc16382c1253a0ae4a478d7d244614b46cd506d9186084c8a488bf20a653f4309904911a620f483690d11fb60b1c160929d05720af473b88cb1afa434ca1988c1254214b4aa891a7116e3ad46ca52a19196084c6cd8e59254150ce6a788c30426234c0da817b1b1e45247f6923724de3c540ee81e328664892868c8c304264524a7e905311a622c486888d51f9e3e3c80182c705820ae415e8e771afa434c72c92251ef6359476050d18426452445f88d3107622c416382c1253a0ae415e8e77119635f486993fd1b36489445b934d05d6153c42688cd20be43448cc53fd9e2a4522836c8c304264524a7e88bf11a622c42f38553116e019c83688d51f9e3e3c8018e5905724ff2836d4fd117e164c2f38d4f1186084c82488d311623b6c41c81c720da233438982c1119551460f4926e9b37084c0338e591b2953f6469918f1186234c10994fd058235f2a7ed053229222fc76f913d29fa2304469883d1186084c16382c11b364a7415c8e771196434c78a8e5928a24a8691292a1116e4dec9a682eb26f2398c87854fd91a63fb46a788c3042622c4a7e927d11963b3487b94271f4e179c1ac923703c60f84937812d024a4d0a87bc8c3042622fc93e8d7d119638344698ec1058e366c94e9563a1a642f678a9224a0a7234c82988bd1d1e230c10990bd058235f285ec8bf1162353c4618213230242f482988bd1d1e179c76f921f20923dcc45b80672ac6497c706808b21ee3e4c84283bf1b5542164618213210a0efc8a750f7a0a622f445f90bd1ee622dc4588d4f1186084c8c08e8f0bce3b7c90f904900ce558c92f8e0d21ee230c1099085076e453aab1d0c7284e506cab15053858e42f482988bf118622c47b694ed262a3b7c10990e5253a488a829c8c30426414c1608d7ca0a722fc85e8edf20a6497a6aec8cd0eee398c4495053a0a63f6c45f88c31c1a353c85e9315058e3b7c4589181042643946ae90a11122224c8d092d9119a488c84987770f0e4d9a6aecd4f1186084c87285e71fb622c473b8f9f036a05ec0ba817102f24e84935926f1aba35047c5908521f6039405e8d8b25fd3e2e7ed88bf1dbe3e2c34492a7a53a488a73bc2c1253a43e2829c8bf11863834458821320a623547e78e77210a43ec0668f7a9cef42841fb88909f9f431c1128f1aa0a70b1c85e88b12302353c461821320a6019c7e78f9fa2a20b0494e8f151195414e8298e151a9e22fc85e9315058e3b7c45888c3042622dc2ae905f0582071c46593b120da2334868869d233221344488893070e1ddc97381ab1f3e39dc87c4f8b8426431c7c590c524493bce4208e9aa0a722fc85e8edf243d43de850841111214bfe10992ff1ef64a7487c8e58a17b0b1c45c4d4f9a9e234aa19d34d01c650ca760d34d05ce3b026a7c5e111623db46a74ecd917e3b7c772806f00ce3b326a7c8bf1a9e22f42a8918e9a9f353c16388b89a9f353c85e88b121ee414c29c8ef3254e235499588c0a1ef22fc76f8d4f21ee42f42f088b123024bc482485510ab222dc8078f432836019c15c88bf22a2489483790f51b2a497c06585f91182)) (q (ReplayFast.packedGroup 6 0x562c46693452356512499a83dd11aa3f5c833885128c220ec41e9059253a523c1e491211f76393c8b8928ea66b44a4460857f24b14d1645f8edf276652a492f921f0aaa162c2c688bf0c0652a4a9d934510b23a7c16088cb0eba542c35694c51d35423e47d8219117e22e476f8f6f1e364d2ca5190c72892235446094a924be3dcc847863f116e2244a9d888f1f7623349bd933505364a74a26907f2b613f4e45f85f924be3f4c28a919b1f9a3eeca184ee7a2ae4c049125157a2e2232c865907922ae3a6c9128e4f1ca63954773950b114649e474991f4aadb22fc824860f233643bc1c18f7ca76718049d9559191962bfc9d48fe30322404c3ed93fba83a4fea872d29d291e488a8dcd01f23714fc62eb93f0a37340a477d8c43119a2b9445e931d260a477caf1907320622b3c566901d0aea2db47f191b89d573aac85a5515a9be06aa8a4c8d3229203fca8a508fa89247b2a8ad149020a5452922d1f92a715456a8a88bf248a22e476f925f229253b484788b1262a3dac872929d2445545645888bf2292491445e85e72a2a22e476f921f229253b4ac85149a292234aa9cd53924d5452616388b1229222fcab69133248a22e498a8edf24be423c8d290f91a9e3e3c863869721ca488c77687550e9e381474d8ff326a6224a6a7c8bf1162353c8a4956d248a22e476f925f211e442c8999315234a487c87c927f218e35f47c3888911264684850863f119a44b4461871702f638340ba90b12742037c0d5838d25b623043109261250a232a7c3c8bf11723b7c92f931522661dcc3be877f1f0e233406f91a11ade06ac448863f1186363ca6f88c12286561a6bed149211e0b046be526186be49fc45f88b91dbe44cc93086211dda47e48fb926d116e375c03395a52749442e2f3910b1d1e1a5a847c8bf11723b7c92290f91162087c10c821324fe230c86392cd289218fc301908f111e3fcc8b984cb242555b6ab688b1229222f42f38697218e442c10c81cb257955b692288bf11723b7c90f91492b2322f445f88b1221640dc45f88b1117a442c92290f92b2255b44665149a1f214e48a45245a48a0c7487c4fef8bf6153c89e51f78882110c8fb5245a48a3fbca8188c3042645244658d7d016a43e43ac88b1117e14e48998edf11a6500c7bc922308d20d649354f5f83560e0c7af4fefa29222c445e85e721f214e434b90c71fde540c461821303960972922c2c111a5540e87c831d2a0645229f8c65b1e354e9610993a4aa0743e43ad88b121f214e4a8188d52166086445f88d327e23b7c41d883d0cbe2144922905321ca50ec9115053a09244f2a1dc219287602d46be5503917e234ca819053116243e429c91331dbe20f49c482191fd609743ad88c127de439491184ed287643c4465877326421c6c3d753efa09245ba9c4d0f90a72540c46988b1271249fc8599449058e22fc7f688d311824fbc46590f925a2543c1aa90530a7220f473b94031b2e0af49135053a1f214e4458939b0d2e0864747d0c71f1d540ea819148a48b235430086032489540e45e85e721f222c49cd85392a06086434b88d50cb223040e58feaa04f40c481350f9917e43e474780ff1172414c45890cb1dbe4c9c32c88c10cbe22f486394ed11a65124a74929d0616232c7bc93111fca3f7445b50f991a6353c45888bf253a0b0416388b921f2558c8c0918f262a4f9c10c81c51f3e0edc0d553e7a0a622fc16388b92ac63b7c9f385f924bd4f9e45888bf058e22e49f38f1b253a0b04ab1918f1dbe4c54757921f1cf60d646ad8dfa9d5f22c49f38f1b106622fc94e82c70582353c45c90f92ac6463c98a90531d5e4f9c4588f1b118240d42f388570c023a7c30188590582232c3eb8fdb235a4a7441b83591ab649bc6fd8f61217a1ab48828888a06b22fc16388b91dbe558c92f4eaf9162558c8c0918f1d5e40d494e88bf05820b1c45c90f9119608649958f15244a3e3c4609135208940d69f3929d058e0b046a788bf117243e44589563231e4c5481a8f1aa17b087c0d5838d20e140d67ed88331122087c81a53e7917e414c16388b91dbe558c8c78d4f262a22c48c08eaf253a0b0487c88cb057a0ae4863865f0cb251249f388c1217a4cac10f925f0c0a18fc84490ad112254ec6a28139027e3eec46690d90cfa484c91191f30146356ca2693fd2b1d4366801921b21b20bcc7ff518f917e22c4ab19181058e22e476f929d058243e44659053117a463ca3e85e7291e1f8c2aa8f1b2696528c8019231218e5124460925f0c0a18fc9f38f19244a3bf410f909caac70b0446588bf20a622c441d9563117a463c2f3948f0fc6152c6af934d26f221bc42b8f611d0220e26afd563117a179c458947d1abe3c6a6cdcd9b298151f616388b9253a22fc76f88bd291e488c296918f058243e410c9151076e51f26afc2c7253a22fc45c8edf2ac622f4a4792230bce3abc82988b1218e197c32c944927ce1a0c6af94a8aac7414cab188bf10b20b1c45c883d1d5e4f2c752945d06b252a29e5d053117e3abc2fc88c106b2543aab1c8bf269a4a7416082c7117220ec7578edf1a9e43e446582bd0572414c4589563279644f48248ea5201a44d485e821f04323c6c7ed85e71cb63eec3fe81b128de3df41aa94a89cb720f445c888d1cb651741ac94a8a8bb46ac1ee912b28ba3eaa752d0532892) (ReplayFast.packedGroup 6 0x3d7c74d81931ca650749064e178582232c15c929d119a22e445f8e1727c208e493f90c5054a0c4c4608e03285a22dc26d84c70c4e1a74a6892df1f5648346ae8e7d2821367e88188c31172515445e8f73116e423e45f88b91dbe4394a76908e9ba717543318f1aa8ab515445f883d1fda22e476f9103118645248f781c7119a374c93e8d9f253a471446588c12af65664a438dbf1c054cbe4668813117214b43c68485265e35fa8e2c8cd042622fc45c8edf253a0ae415e82c121a6232cabd8067238a380c90a94ed1b2a3ad48d351c5919a204c45c852d0f1a121499791a6aaf722dc2ac957a9ba7374c573914928aa47bc46681c72206230c10988bf1a1e20f441d8fed11723b7c5d08b691a3a52a493e8d9f253a0af48d588cb182e471446a8ec30cce53e47e288b700ce04ac8288dd91ebd3f1646a883d107622e422e8fef27b63f147d554f99186084c0f481df24de04b4a7c4ec391aa52f48a481c7117e22e476f88c311822dfc98b8f2507c25664a438bcf1b7e3b0aaccc8bf11723b7ca7695991ed936fe45c852d2006566691194031ab53b0e5d088c3268e2c647718b751fe246dcad68b0d23822dc480f90291d8a4c1c9618a3723d63d2c56b8aef16124a7c5b6901d20623b0cab39167239247348af8f3f238e23540e38213117e22e476f8cb319e229b47019599116e3d5c6df845d26163cec9fc83832026153c9898f5ea38b22fc7f6927d182e232c94e8d9f22ce4d1c58c8ee316ea4724573914923de310c46681c71a1e20f445c8edf146e4c1c9618d1d1966543c80c88c116fa44549678ff123d653b429691b71e9641845368e03239a3d3c5e78f47116e2c348ee8aef08ba47048af8b0922422dc494f90f1203e2db477f9029203a3bec81895e3238a5604213957729a546a694e82c111964b3ea0192ceab7f56fca774e038426019c70152cf838e084c96791a91b7a22fc45c8edf26223de490988b724da13248408fd11d4e0e0c9f082a32239374e8a4945523de23340e391031186084c45f8fed11723b7ca54927d1b3e523c15e90e51196434ca76852d22b6423c91288b70626154c1e083c3261241341c18dd3024a120c9d2557b89064132aced29d291e44827e2c777109e3f1444690592aed51568818df9917222fc76f88bd21ca14b4a7688c3042637e4ab288cc9bf322f445f88b91dbe230c84788b70aa644f445f88c31c1a084c45e883d107622e476f929d291e0ae415e82c1211e44849118f3321a6232c8268e050a5a38746f78df922b6513c72c92251ef6358c79492b90c163caca2a959d2af643c2847c067042622fc45c8edf253a523c15c92230a5a380a881c2c72292440c8f788cd117e22e476f908f2892432c7c788bf2292440c8f788cd11723b7ca24908f1dea2b9c5b491671a3a32cc5e790c514da3f5ca30953b243e497c16088d52272192c32486470b82180c2fc88cb182e40645cf8a5316022c644608b7f205e4b0c771931722d63d245ba95ad15ae3fc45868aef236e470458491dd16e24a7c8af901f16da40a480e8efb2062578ca628c43119a53bc9e14fd7917e452488191ef119a22e476f9449211e3bd40e38fed107a52a46cf82bd2356568c7eb88c1225217e49f79259225649bc95690f10afa4cf27ebcae7117247bc4669449218a29b49618f491e9e3fb493e8c17119652a48d582bd253a20f441d927f0a5214dc5e78a371886071c5b491671a3a32cc98b950f07c23c9456b88d520ce47ac57794bd1fae388c8398b0f22c256ec7ae8b7516e247548e9916b1fce51445bf901f239e47748af93a70b82170ca6a913d209a180c0958e9b1ab6393c89053a79c462b9c58c93a723be17d495a9294a8a34fbca284fe79dfe3f9c98c52959a1e3cfc8e388d51196071c6788f571b7e339c98593f91cde0e0c8098d5b252a4feaa16c8bf11723b7c94e82b90582232c890942d116e019c6cd4e79918217e441e885710b243c47438e789deb22fc76f914923de23347b694491e363e3e10c8f8f1dea5184a9d8e1b24bd3bd60e38fed107620f4a5491ab1dea23042fc93ef225649bc87895b527a93bd68d581c71eea0f84834812d024a4fe477a83792b415126a24907ea11f423c2ed8feaa11f22fc45c8edf2766452488191ef119a071c7b68feb211e3dbc7aa85512a8e204c7848f8f24b2369c341883d29520b044608d9f253a523c15e83dd119651948c1912111aa456c8ab5103858e440a70dce1711a9440e45f88bd220615442ed959311723b7c92c8f09276644f4460883d253a523c15c82bd05824484911913b119614b43ed8e1b22b64dac42b908f1ede55940e5907528ca1a0c466915711a9440e45e82c71fd722fc45c8edf1ede3fac34490e49fd745247b781cb2b162334082908f04ba431c45f88b91dbe4ecca0d86971fd6235442894611fda20ec41e94a91b3e0b0494e948f057a440c465912122b641641e48ee707853fae08281cb117e3b7c7f59061118217e492c8fd30aa61554a5488b7288e019cab64f6fa11e22fc45c8edf276645247b78fdb2b1623349a291ab28924cd486590c507ba0f8c46a906710a2518441d883d20b20b0494e948f057a0f241e188cb2242456c773cfbb06263b9a7b7c8bf1dbe3dbc8018f1b2aca5124466907fa952497c31f953aa11f22fc45c8edf27664524109908f1fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x22f445c925f0bf2230498b95ad2a7a2dd48b38b7f1fe2474c58688a911aa53a4465929d1d2e305c3028603243e41247b888b7146e40646878d1d2b0232cc2e485c70b8247bc0e388cd1886576c9358ddd20a2531478b8e9b23f23de41c18149220641ec8f5947722421a3429683c9173e2b5c5e78a6d074246dc577916b20e63aa48ee8f31263a4462967d2cf235221ec43c88bf107a20ec72c5307820a072c112821104b939664619149238a39648f788bca35322a446a88c107ba52a26dcc8b90a5a121429084f7234d4b3e43488bf107a22e476f9149259e17e432c916f0aa216f445e926723de4712967c8a911aa23041ee94a8ab230b1ca2a88a92272347468791c7229256045b488bf11723b7cac892cf24be36e44618ba1117e383445e88b9262a45248f788cd038e3b7c45488d5253a0ae415e82c111965314a3491a929da4c1c2968e03116d4c1e16088cb253a22fc45c8edf260e11745be8629224151a645e88b911820f74935823923f251a48454db9917a22fc45c9315229222a446a81c71b7a47bc62188cd15ce3b7c51b8b192032343c68e958122ce32cc2fc88c116fe516c8f88ddd24de0f7498b91f91b720e0c0a294e91b324a74ad693e11196305cad193ed1ef24484ad982a306320c4ca62868d0a5a519c5ba8f25179e29b48f68ff120f647ac7a39073048208e46a591d315de45848518b9f11f645ac5878f5d236e06c45b891dd1ab2407c8af8f50a59f452445e88a911aa2da445f883d2a1e23045be92cf11862e847e888b7260f2c649a38ee316ea3fc48db8ae7146e22e488a92a3260e47ac7a58f4f161a47045b8901f20523b148b3902f239a22f48f78c43119a22fc76f901919664a7416091a91196305c346852d08ba457c5e78a6d22423bec7a384bd2b7d3f4610981c711aa019c0958fd1210237f49f0838307b20c24aee52cf917222a446a88bf2a1e230476f8b69259e49626fec2131ebd4b3e58c8ae7117222a446a88bf117a543c4609115146e4a8c83d8f4f2b662dd48b38b7d1fe2474c32c886910f621e441e883b229247bc62188cd038e3b7c80c8cb3253a0ae415e82c12b46232c60b91eb1d2e4b3c5368dfd1e8e11749888aef22421a3458790f1179e470477f916b16e2407c8e791dd22be477c8398d4329120e0c36a941d21d54b3e94e88bf117a543c46086590bf220f445c8edf229214b48d49179234d37f645b88c1117a47bc45c88bf1bfa4b3ca768e029bfb23042fc9267201a3c846fe91451cca158c88492bb25253a5e45c84670a6e488a732c8c10bf2399474b90f11d0e3a7aac8c8bf11723b7ca2a88a92272347468791c716d2564490f925f1ee622dca92908f1185549645f88a92272347468791c72292560430186050bf22dfc46088b700ce22fc2aa854b209222e476f8a371152235480c8cb322920ae415e82c1291e4394ace908f2b464fb446594ed0d1a1a1c294852d0a6e2e7c5e78a6d1e9254940e381cf038224945728f4f1e6a2334a628f2523d63d1c8dc4f3591aa3cd446083dd116e019c175829b25d23e5490d83cb29ca0bf40709097072a107c21490d5299a053c1358f22a3732c645728aef161e47045b8901f20523bec60b9167205e45acad98b751fe246dc8ee915f188646e4a778acd2bc641cc8039030aa4b0b04465948f057a4a745bf88c10aaa152c82490191966562c46694c51e4a519c8f58f472a4a3b4c8dc859302b604e4a8593e11ca60a9474d92071d6a1a7c7688f7aa373305c8b3902f22d62c64ad98b751fe246dc8ee915f188623344658ae515de2c3c8e08b71203e46e42b68acf246241cc8fa940123bd564645f883b107a21e443d95911cb3230c10988bf11723b7c45482b9057a0b04a4790e52b3a423c86988cb29da1a1c294852d116e456c72c95650aa6513c9128f7b119a44f46b28d63060a3ab48268f3308f238746f78f29087e4acc95c92bf0a12182c2838f2b22d24f6c87886d528ea43ac713879eab2322a446a95912ada22fc45c8edf179e21a45b490e50d02458c92c88c107ba52a28b1c8b9117e3b7c872852d14da523c16088cb22b653b415c82bd2b46567441e8b192292183c2a988b7211e2e7c8069171226a486c90a818915fe458a90ad225242a0b8c6ca521b85d60a6c90d944d1b29564645f88b91dbe1a34872556d917e22e476f88a911aa55b492c950f118155b65e78b69117e154c45b806720924524ac588cd10d220f441d8fed11723b7c58c88a911aa4a7415c82bd0582523c872959d211e568c340852d22e22e7cab68a6d2b22458e8b190751181458e8b38ee316ea47248b592c31e920b0460b8c43119a28dc45c901919664454878911123d63ad4839928d15ae3dec5788b0d293e2c248e09163253e2dc48b68b6d23aa478c8eb91b723a240c48ee8efb2bc6457ca775455858e5152931c60f0afe498a881c8bd117247c48fc91211c0a43c474d88c109960f7411c908aa8ab22fc45c8edf28aa487c92f91031b3e22fc8a491ef119a54ec85081c71186084c70a8e0d20924a7415c82bd0582434c8cf9249218e544c0bc81751c2e2354427884d218a088ca6894311f7617240d55431911250c43c69224a9a3412445f80630326466c1e483c1052a361a862c8cb0426412445f88b91dbe3c6c86285c11c0622dc34e845d29a246648908eb91c0a) (ReplayFast.packedGroup 6 0x57aeaf586031de6419aa61c8bf2b2245248918551117a0d648de88cd117243b46e9841527ba232ca6283c9079e103c1e895312646156445b9049072a10ac808951d29860ae49454dd3917e448c2a888bd038e374a869d0d32439374e89191492b220bb445c88bf0aa222f41ac93231ba62334a988edf0ab222dc2ad90ed20923db41ba837f2a3a230433382c11196531499b932f21964c027b6c8b9117a3d9c935929d1ef154c646a95311171530e46088bd2bd617e4a61926ea66f230446195eb0bf2196499b926ea80f22f41ac84190792106c91b5531917e3b7c99191492246154445e83590ab222dc87690492b220e1c0e380672a62501c0db8f6d079e497ca8e8f8d20853db645f85c11eda154445e81c72b220bb497192d727d54c8e10f9590a2470b1cac89149070e087c82482ed117e448c45e93232102232c45b9037079e4b8281bc8b91ece4a749885123a24656441c3821f117e40dc2a9919b116e3f6c9a5908f1185448e163959122920e1c10f904905da22fc45c9123117a4c8c84088cb116e4b841e792d8a5c322f41ac92e0a5b322e47b3929d2621448e46a9591070e087c17688bf206e154c8cd917f224622dc7ed932703163d9c96c852d218648941e8915101163fec1d790db235d43b68249591117e3fb441d86130c1e43b446a92af0aa222f41ac911f297622f4a5b88b906b20bb445f810503a20974874923724de4a746ff8f7906fe3d9aa5dd591117e154445e94b7223e156445b90492976411498094ed254e3db2822c8b9200614b4953cd5b254d4fae1c385c127d5447e10e82172977230c32f934b0b7252ea957d591110e22147f682ed2292087c1c38fa5117a448c7b382c711713e961c3821f06b2071c8f793231f4a420497388cd11960a9495750ed917e56448a490ed0aa222f41ac8dd3119a447c16088ca9ba7071c8de511fab2243b445f8551117a0d64a8794b71172447c4608559116e184c4438873107a0bb46e98105260e074412e9045209e4a7489a88c31b7248726e9d591117e543c7f694b71172447c4608559116e183c3098887110a21cc41e8dd31fde0fdca78932f260253b47b690cb250a177c2df866521e2130ca07530185da413c980921da43a23bc90a4fef918619647f78ffca23f230445f854d0c1e2214439883d1076085c461911f0cb23fbe2dc9266a5c7564417688bf043e0e1c2de841907ee4b8a876d0ed058e22e2876d591043e3fb41769149070e10641fb88c3117e184c443888510e620f441d904925b2448c45e8359038e3e94840950f03560a9445b88c121da3fbc8ba912f1cca4b8a891c387043e22fc81b912323355646ac89455117a0d64469545591a651542ed88bf2b2244341ac948f2275515646994552b45444680e91e316fe45b48888decab472c64ac8914906b22b9415c82bd2b464b0c45c88bf1dbe43942968a6d1e923d3cad98f3d29da343cace929d06ae232c234915b182e0d441a5910d1a3a32cc5b48b751d2e22a4343868d11aa56047ce923123262f3c80c90490aa6155445b93a9211e2c345cf91c123922dc48b591d5236e47748af956f203e40a477d8c111ff23a24a85920b249a233415294992436425ca724ff9a5863d2474f8ebb1d3a3fe4ab88acd22022b5c8398aef22c2367274bc8b9117e3b7c87285290a5a53b48a4959106ae232c94e8e972b3a0af4234915b06a24434a9d88cd05d60a6c1c495651f2a42ac90c821904264da4a4c8da9118649347bd8e531bea38947568d890e3e4aac78d916f294617e482485551fb6497c0d8883d296a4bea78dc8c1261a1342a9dc8bf11723b7cace959107da0af494e8357119611a41a88359221a47f4a85953b1fb6072ca138f1b1f3a48c48c9862b0aa63a2446088b71d3e50449bb908f206642b4461946724be38f4abe553b917e22e476f959d253a4524ac88357119611a4886950b1ca60ae48ad835106960d64a9d883d1bf24fc48378313220e35d47568fbb251d54ee45f8edf243e497ca9d94c5209238146fe930ea0df22fc45c8edf2b3a4a74ac88357119611a4886950b1ca6439429694ed22b60d6441e8df927e241bc91291511ac20ec47bd919b1d6a54b489e53f1917e22e476f959122920d646fc93b3107a4a741ab88cb08d24434a8591fd16d243942968a6d0a52343c15c82bd2b463a5cace83ed22b60d4468e821904262f3c9f890792ac22304a3391d318860a6c1c483c51d7a4b7489e4ebda092183c0d88ebd1f863dfc46a904b25015586ab090f0a0f337d47298e011d3641e42808f2d2821474e60b8b1915ca4b0c7a48f4f2b662dd479e88cb23fa4ea458691c116e247548e9916b173e46dc8ee915f107a22e42348a372756519c7928ad723d62bbc9c19073253e3b3c5b6916d23ae478c81490311df6578c98288511d7a44bc30792dd8c0a4b7482d530599662354ac090192609515616388d2ab23234c16388bf1172564476f9455259e497ca2d88c31c1a487c78488bd229217248f78213119a471475894c50f0e232c4458df12142065c92480cd018a3a628e2d149117e22e476f959128aa4b3c78488bd23de487c92f945b1186383482488a911aa22f40e388bf11723b7c94e82bd238a51a2a2dc8bf2b2222e476f9455259e497c51b88a9229223542fc88c128b60f746cc95a327da2da4a468f0915ce)) (q (ReplayFast.packedGroup 6 0x3bc6466878d245147a645d878b094e48a28edc10b04b94e7614d83cca66722ec23f9332a87b2004a1e5489a9124e744609317117946363c5918ca9970b1c45c852d253a523c8729481094e519a9e9cde527a63a729c7c8c31e8a3a6c42c9278a32b405c45d88b11b95567eacf88c0a2f722fc2aa917aa73f22f42a58555273d510e03588b70a5a510a9acc77b1d964d4c8bc822526b22352aaec5f9118208b478951158bce445445e52538c06494a88ad0cd27f240528b6cfed243d548e8639522a3c728dc45c901d23c62dfc8b691152aba3b3aab3cf3b1eae559c6068c21187a479c8ca938f29953b8e7718f3d205e45ac5ba8ff1236e47748af92c31e924a3458691c116e2407c8148efb182230948f38ad71886233451b88b91816308461e91db299647a460e8cb7180e3bc4af191d9206230dc80e8eff16da3c5c94f91eb161241cc57851b3915646ca9c7d491271d405ea5b9016ab9704ccae553bfa356180c2fc8f1126d9405e80b831d202e22e49df8fdb03964e6a9dfc8d3277e22fc80b914911723b7c29c8f09200a22f49688f7923e20c6c1e083c31b8e376a784c8d311724efc45f8edf1e1222e445f93bf200a405c29c88b30bb61a5c94d94871182196446182112a8d521ea43944b29514efe8a493bf070e4f7c45e901711a60d6418d83c0a7bf4efc80b88b90a7222fc76f93f3119645241c393df11a54efe9df8f83202e22e445f8edf2292234c45e835911724c5429c958b119a54bc7dd93df11961d647bc926aa77f3e0c80b88b90a7222fc76f93f31196405c8a488d306ae4efc466952f1f764f7a7c1c8d322923e0c45e83592b22233414d8fa2ab2356444608f83117a45949b988ca9f07405c45f88d311723b7c29c90e4a7e722e43ac93f2a2cb22fc469914906b2405c3bf883d117214e476f88b30eb2459494293111f06469c7d888b71f5e397c7e8912eab2322fc4699017117214e476f914925a2564445e83591ef247c46c1940306f24f7c4655591917e22e476f90170a724b4491188d308d20b04465501791a60b1c80b88bf11723b7cac8912310fa3e9478481c71179405e7d29149117e22e48028edf146e448c45488d5202e406489c8d0f2b22220c43e8cb319e246f46de88cd188643b420a83d1079e41745b48f091ee2497c9ef83c1079241242ad9167117a2b9c4658c1705460e7c1ca839920224b6ca3593651e8255c44608b7d2b5a445499791430bf23b54536956b11862e847a590731e8e40b49839485205e2bc48b08bcf2a7a2c3498f916b1eba3d6c5ba91e516de2dc47f891e123ae40748db90292062477477d95e322be559c60694ef1d7e30848da8c39187a45747b28ec92992500477f8f9721723a6c87891a710921a0493450eda1da564445f88b91dbe448c43e921f2b2245247d288bf117240148de88cd224621f4441946b1dbe413ca76928505da22a446a9323243a501c1bf83752af6547446090f11d6a41242ac88bd020603e4a768dbd117e22e476f929d05720c647bd8f791b2a0f0c936839f25f148767d288bf11723b7c891959110fa3c22827d59122923e9445f88b9200a46f44668edf2646448c45488d5110621b443e82ed0582413c465957b28d63c24a03837506fe5474460932f243a4c0489a912e9f4b0b1cac883872646448c43e88bf11723b7c7d28f6720ba0f3c7b9855522fe22dc84794ed21c9423e99191232b2221b417688bf11723b7c15c90e5211e1a0429688c3243a3dfc89a92789ecf3e9445f88b91dbe56441c3932305da3d9c8724fa5917e22e476f95912246220c440887d229222f47d2921ea647087cac85123858e448c0e388bf2b224c8c45c8edf043e0bb482e88bd2a623d9c8725123917222fc9918edf243e56448a488b9117e448c80291bd119a3b7cac9957b0582232aac9c8bf2b26420445c91492246401499195911dbe4174176950f118252a494e83e11eda414409c954f08323d9c1e48f791bc23f727b6d591117e4c8c45c8edf20ba420417690e5070e3d9aa87d50f1eda199c865550f917222fc9918edf243e56448a488b9117e448c80291bd119a3b7ca87957b21db0b04465550fab26235445f88b92292448c80295912a1e230417693231dbe4204876903908223db4a7681052a264b34ab98d7920a13db6ac88873117e20f48409123229222e480291bd1dbe0bb4160904f11964cbc980921d226a44ba81cc8b9200a46f4466905d27be0f24465957b20723db2876d0812b2222e445f93231dbe4174176838721d9564e8409123117e4c8cac888b91dbe417417688bd0bb6564ca988f672a8e3daaa98c3872b2143b645c8f6721c9420610f9590a24722fc991959111723b7c82e82ed043e0e1c7b391231fb6072c7b55123a292564445f932311723b7c82e821f05da0e1c7b393df1196448c45e9081116e4a749885123917e22e476f90e4a6470b1c99188bf2246154445e90ed2b2222e476f95311ba60f44207925f27ba3f6c0e894272696230c70682b9233d4f7687688bf11723b7cac88dd324be0f3c20783d1082a54c499191492246154445e83590ab222dc2ad904905da46f49ee83c10792233446582a3052a5314a618fb911824cdc333932f21960ae48694fb9917e156c2a690592292154445e835920924b6c75d8fb91f2e57ac461912d1c1a08dc92480c91b0d) (ReplayFast.packedGroup 6 0x179c45e903f1e5e3f6c4589017274649ac6ad95151c56235485988510cbe086c45f88911dbe495c9294e2b9c5622fc76f93cd24be3a6c8f684cb015e424a9d1c52d2896529c46190a70f1a23342f388bd207e3cbc7ed88b106aa22fc76f925f07da4e8c46a8e2b2aa63c4a9d1c8b10a5a512c9bd878b294e230c2f388bd06be232c45f8edf07da497c6c8958d06aa429c3c688cd207e3cbc7ed90b310a24e8c72b8e2b2aba3c3c6aa8139219a4d1c0d893d3061237a421b53a39162201c9d18891116e0e4410d9082a79b4f3445f54a7a53a429ca25878d119a529c3c5877b26f6179c45e903f1fb614b445891ad118243c4a80926b23f242fc27695a72649540687885e7117a3cbc7ed834f06be0d544658f8d117e06d40d88edf041e0df48d384ed2a024e8422e8fbf11aa22dc80a8d7b1dd249cc04480b104fe50528d6d0a728961e3446685e7117a40fc7978fdb0a5a22c48d694df06aa3e3445f81b503623b7c107837d1aaa497c93f91151b22431c7bc80af0c46402aa6fd0a728961e3446685e7117a40fc7978fdb2a2a537c80250a7a8961e3446685e71fb614b480b8ee500d622dc25190a7230a50bc16388d2a30b01ac45b88bd207e4ec44695005a8961e34466878b0bce22f481f85eb0bb23cbc7ed852d1162405c802820f124222dc93f81b1117e5614251854f218e3b9402f806524be429c6c88641230a38247078fbd294a4a1c06984f51d564e6c9d888d2a73750bc27687512736234a755d18d099613144608eab20153ef63bd8fdb106220ac88888d3276250bc7de88cb21724ac2a25c5e7117a40fc7978fdb1162512c46195c1232a22244668fbb288652f6a5e81aaab83512c46185e7117a40fc7978fdb1e2222faa25c5e7117a40fc45890172896570494c88bd1e5e3f6c296901724523b949a481ab2a7222dc1c88039007a233470088caab833cbc7ed88bf1dbe570492f544b8bce22f481f8f2f1fb622c480b9195111223347dd94430356512c45f8edf24bd512e7978fdb2b8222fa788c215117a14b480b8edf208e3b949a49539116e00e494e8f789b8f42ec82a88c12b1a230aae0cedf1c8e14b482392751dca570444788890c923eec6e355c1842a086c461863d2b8137469358dd11e014fce45c8edf27e547b68f685f91e21551e76f88bea90f53b491e53bda0924a1484993bd119555569119555212551c62519470a3b3476445c529b9116256c4474ddb83960972998c8c5038a086c91d50059e5e3f6c841892129fd4d767dd838926ba2222993d327200a22fc94e93309b8f06c449088c2a66322e476f88d3117a0d64a769223266249aca01927d1195401680288d2a77b47e49de50fd9fda497a9dad4ed0216488a7ccd37b1f3148ce9198ecb044a4ed446a88c1114a43f2968c7e311960b044694d918c0a3642802c8bf21c23c2645c8edf21c9452616388b89f4720ec45f4eef917e3b7c90f4f5f9dbe49627bec8c1118617e473c8f7c9cdb3b7c45c4e699cd239b4a4453bd8b224ef29c5c1c520c54ef69de88bc9df3229477c4dcf9b9e22e2929d2531175381e16188b89c6712847195551aaa222e27e0cf2f200545be8b788bea65342844474dcf9b9e4ca2969d2d311793ed67da8fc09c6738cc70353fd82aa4ff29cfd39f2715532e15e94caab97572c7af5539aa7222f29d9d3b3117d5676163959ca1cb0b1c8724fdd9fba22f27efce331fbd52e602094b8a85f143ca1754c5907a53129cbd497272d43a646194ed0a1e50848065121a9da14b485d4e47a092487a7d4c10b04b943f62b390fd1f5152b646088c30bf222e4aba84c7295a44ac2c08e4722413b7e2528edeab0b22fcac2921f1dbf3b7c45d51118ffa201c74f520582664812acbcf472b2e4442adcd5b92461402645e88b924d61d74804539d87124e72998d1f9266222f2964c2a10536232c96488cc9c5f22fc25293b29c6338c471788b9292a488a787c8bf02b25024787925ea5a7074496990e89c7f38fc45f88d31dde22e480b88bb0a5a3cbc7d190031162541c8f788cc9f47234c0e8929d21ca3de48f84e3f8256234c45c9049202e22ec29688b708fa38fc22e82c111953bbe45c90171176129445f55bda14e4194ade4f2fa96e22fc80b88bb1172129479790171dde541c14d88cc9e5f176c45e85e11e5e234c1ac8fa29e5f233480b88bb0f1a405c45d88cd090a22e482388be9ddf3bbc870c8b9202e43827e0c3c307920a947dd8fc09ddf0b1c4695347917a535c8668f00a6934d24772847d0355435e3bd90d6a5474a8c7a48ad715de2c248b0934720e63bbc46154bd924206c296dc37907064b6a910d2e72441420e03590829e4318047909220a0334064a5e88d49ccf383c73386431e5d4e6e7de88caa4a7230c703941f0ef63a6a703c8c31c0e45c47a29252a94f405ca53540ba24a502a78bc039025605b2738c8c11dfe39c2892c47f22493bfe1ac88d29ce339c446954b9a02e52e445d52d5a53a469aa4ac49d292949167ed81cb2005380694288bd117622e4832878d09ee380491490b91dca49149114edd9dba224496a888ca3d347a4a1f50ef8cbe22a434b53859176541c3c6938521dd47663a884c7290138fe45d88b9116e128c9148e3f214d50be2899093244638e4a174e3fa126488c71f942f9c9250baa7ac8bb0f1a53d28f7c35923dd))) (q (q (ReplayFast.packedGroup 6 0x3f0e1ac8fc3253a3b3aad3d1d5038a569c10d938b29da36ec45c954726920e1c8de88cd0f1a405ca059228a37b0d648de5349a6925464998542fa3aa22e4234942ea663405c8ea9331117e0f3c7f695a7271653b49a4906525ce36ec45c94090436071491493331dca4494a058485116e0dec9be8d711186563446091a706be508a998d01723aa569c9c594ed269241949738dbb117250249988ecb04360714781922926663b94892940b090a3e4445b9221071a0dec88b90711ae205dc45f88c324ce17e4460927d234f22e4a7688cb28b23b3c88691a70d32481c23493b0a34f475445c945909ee469a781d1d50f1a4d228d3d4ed234e3de47818fdd11814d2645f91d5119a0e446dd94092b4e4e2ca769331043607149a4916d2312488484c88c1045a235417488a50832555c449883d2425555e4059557232d42668ea821b038a0e448c49099107a487a84cd5a726623b2c10d81c5213249f44655099a02e22e41c8928505d2131c20c925307f607f49fc81b6a2db47546dd88b92b4e4e2ca7688770f16220c92788cb242623048c69284a6934d248ea8dbb1172569c9c594ed038a1e2c4418877242623048c693bd22d9484e80b8dbb1172569c9988ecb271653b4116822124a650647219212a6933fb446683912b4e4e2ca76821b038a487a973c8bf202e0a946dd88b92812569c9c594ed2662086c76f92e70582232c1c38713119a0ba494293491fda221c439887d107a52a420c92751f6242629a4d1d5119a0ba445c8edf0436071481f9349116e01aca5590df036e37ac74e8d77253a3b3a9a4d1d511723b7c22e934921264c42973d5a726624e2c6dd82a506be232c1c3871325ce230411688d5044253b48c188a5202e475445c8edf1d964a147ec92530eae38c43c5883d0d7e4562973d01723aa2334174835f11960d546dd88b91dbe5024ad393311d964e2ca76821b038a4a14263918d23d24624973921922da10649108de727f24e840db81771f1a4b926ddd5a7043607147f454098436569c0e28fe9253a502445c9547069e569c9c594ed038a22fc6dd812b116e373c91b4dbb869e36ec6ec8dcf1d9e22da6ddc34f246d50268ea81c50436569c9c594ed1fda502445b88bf096636ec46193e5202e4754914903f269136ee8ea9409116e3fb4ad3938b038a40fc8ea88bf096636ec6da8f73219a23042fc90fc9ee70d3c0b6926f1ee602dc45c5459a8b24752a04c8bf2b4e086c0e294091dbe3fa445c5409917e04ac1a795a7271653b40e290e528113e468ea8ee5090a06d29f2c8bf041e569c9988221038a4e2c9f28f91291a381a7c8c77b23a9381e9c594ed1fd2381a9f2d3e523a9381e460929d234d48861c392211c0e569c10d81c51f224e2ca7694bd1f321062703d1d510e640fa910d0172b4e4e2ca76821b038a230c91492750c920e1c43992209d9f4fdc0b6548d8f1647527add29f1eb62c64a468ecea97350fc45f535da3aa0e1c9ae5003a87e22fa7a9c8bd11a652dc1ac926b28363d4aa1fd1d50a5a3b7ca1f929d200638e646994b721ca0b0491188bd119647e4a01926aa87f4754469852d1dbe50fc87288bca87f0d644694e49a02e230ca0f887124a53bc680b91d51dca01ac77853b1a76247e47ee88b6a00747547ed81cb2005569e94e95a6a817502c8ea5093a02e424c724943f1c7248a2ad3d1d52b4e22f4a5c8887207e072c70388b921c2554493591f92532488aaa8c8bd06b2234a703c2c711a552e680b91d5070e569c45e821b2972232c70394b71172554471f88b71dee3b9494c92289c0f52dc87054b9a3aa52e42968e06a973569c45e94b906ba072c9e388b7025649aa9e3d5a7117a52e41ae81cb24d6475480b95a7117a52e41ae83870436072c09688bf09664f1ca7b9229119a3b9414c81af079a37946b94e339c6e38ca852c18302ee429290fd01724524b9c90f5009a94e22e2a8cc78d23a9569e46991d5253a0b1ca4788b921c24a649115409a3aa49aca0495a72a324024465538ba7162312a0bd1d5294e4154a0b4f3da02e29aa8ead017117556b6ad695b3161a47045bb8b7323aa46dc8ee8f3d239245ac7988b6d23ae478cacd530da61a515aa11c03d02d9431e1108dda9ee73fb47b95303914a4c0a6e3d0171176529c6e35017a02e23140e59017118a086408290172469506e16088d29f833f044624f5da3823d7458c948d1611529e458852d294e506c80190c70396508c3bd878b11a643bc6ed91db264d43be863820f118622fc16090ef1dbe232c46a925f279a47b474d84cb058e4a12a11d4231162529c801941b0a5a4ca4ac288d2a653431c4589017041e086c46188bf26523a3494d865b21de3b7c7339274ab0b14b480b88b1294e400c94c92291dca49d40e5941b117e561492f90490b8e18f48cb88c31112439478854239162529c80181cb2836405c32c88c3041e22fcac290492846465c96a904711120e1c97352d5917e22c4a53941b218e196480188c3041e14b40e58edf0ef61e2c8ed92d4a84722c4a53941b2846188445f8edf2b0a400c32c88c3041e14b40e590c7202e3b9482391b311a63ea49de51b3917a14b48d988d51162506c32c88c32006072c3c688cd00d6418445b951b25a2128c22d918aa94f234ca5388c328965634460544b8a5a512ca5388c3214e1e34466878b0ef6) (ReplayFast.packedGroup 6 0x714ac68dc7118253b408780fb045a0f7473894e911964ff47f283551b8a372418c830b062a56f483b928321424a6c3c6942f242e3534a73926e9fcb0714a8382c7117223547af8dc70616475446a90c711860b1c45c8f5f2b1a23041ee822d117e3f94866955d24bd4ff616388b91ebe4124777526ba4d63c0409c93fca18f0714a838f5f218e230481f82c11195431e8ea820f218e08840859009247540fe8ea929d1ebe569c81f820f2a0e071416388b9294e505c91a8eef29da488c9de8fbb231a22227afd1d52a0e07147af820f058e22e4801923529da43c409588b7249e232c94e9470a1e3541c7af82c7041e071445c9003246a53b487882c111964a74911d1d5117251c491188b723f211a4778926b1ba206dc1aa8f8ca1e33d7c16390f124fa232a878cfbb041e0714ad395071172400c91d82211182415446a88a5246a53b445f91d5117220f4942918d21e24d4c4464f5f9ebe0b1c45c4f5f917e230c41e924f11963d7c72488c1283e0b1c942541fa3aa405c8c684c7283d39268ea8f5f249e232c0e28e4902163bfc71b8e350ea244c47bc8f529dff405c8ea8f5f249e232c724810b250a03ec087883d1dfe230c0e2941f1d8e47a43c6877b1dca3a6c7848eac9c933d7c92788cb107a541c80181c5247a3b2c7249419058e4a12801c8b120053ab6756835929520f8418c8f7b07124e7490c8de304f609f49fc8d869ebf475441d883d2a0e0714a76852d247a3d7c890913d23aa14b441d94ed038a48f47af912111aa541c8c18ecb118618049818359295144f68ea88d5114a460c76588c324ce403489e8e131cfe3d1482f8e4d20d13d7e8ea94ed038a14b491e8ecb249e232c41e88c3118217e47af905322f239e4878906b2aea44ac7438585235652bca548ebb06aa0b1c88d935723b13bfe4668eff2a0e569c0e288bf23aa20243c688c31df252a441e88d5253a38e483a88c0aa0f475480b95a7038a0d64a83820f117e464465991ef119a4dbcacf94a9253a20f4a5b88b9146e38e4460931720ea2354a108fed29da0c64a7a9309116e04e476754219152400a7f6cf3d23aa230c45f8fed295220f471c88c120ea2354a10941b182e2da48b38b9f16fe40bc9d792c31e924a3456b82bd1e4a47ac8398af1161e56ec7ae8b771fe246dc8e68b71203e40a4762915f1a1e347479f91c710a2232c80c91ab1076310c4668cf117a248f477d8f75291e38bc872959d2ace45c4af19031203a2db4a1c8e4f1ca63f6493b950b10f241648fa95b71d263a44152914124f150e680b91d51e7a4ebc9618f4915ae47ac8398af10f1a3d1474d925d28723ad423f8b191ef64a7ca4f92a49c7347548d588c30bf238e4a76949b247a3b2c0f391792851567ea83820f118622fcacf85f924bd567e8ea950723de4dbc1ac81c51182567ca2c92db1be1516679e91d52a0e083c5cf8b7f11864ebc9618f4911824c5c9468ad72b3e2b9c5778b0f2b763d745bb8ff1236e2da45b8901f20523b148b3902f239a0d640e2919123de4dbc935926f2b4e23343c68c43196622fc6788d1d1196305c8af945927ee4e4c5e890bb247a552477d88d51e7e460c0f0888b143a343c89394971a8e203c8e38a3706122c649518ca7253e2db480e90312bc63c84ab353f7a3aa541c8f7936f06b20714acf926b117e449c870929d1ef1516680b91d5041e230c465878d117e53b4085927529ea22e445b945927ed567e8ea88c123de23343c69507041e230c45f81c524be3644acf8ee12b4208b48f6831923aa532c91e55a1a3aa405cad3919123de23343c69507117e497c6c8959f2b42083c4618601287a37c446591fd1d3e39bc67491f51cba305c77082a31b1a550c30188c126de32cc5cf8b6906b233c468e81c511aa3cfc42894612a8a222c5e894971a1e2c648e38f572a6e48f4aa4822904563cc4a48925d24f23b940d88181216a4f8c46b5491a3aa405c79e949111824c5c5bf88cd275e14343228b01253a3f7ca9392c51dc61ab44208db71e2d3cc680b8f3d23aa18043c6943d1d3e52448b38b7f205e51845e8916b1e624ebc9618f4911824c5c94695b316ea3fc48db91dd181e30948f388511116180c56b922924ea53d437384f70c8a46c46178b01220230ec586907323822bc45b88b09203e4a7c8148b6d1df6407460590311842578ca31929d1fbd54de80b88cb29da042c914927511721bcca2c9536ab3f2304ad38fbb06f20e0c9ae888b219a460c4af959f11a946468c8941b119546468c891d5202e541c0e29205119a4dbc9df912511aa4db4460822d291653d445b88bf25a60b1c9f9548ba3aa53b4a45536daa0e083c46188bf0bf2497a9dfd507041e22fc9df8359038a38e29dfd1d506b252a48d5883b107a1e0c46181c529da14bc299923d11723b2c9df936d084a56847da8383116e37fc78b536da3aa230c46a936d10a238ca902c359038a562a892d1d50f06229caa2550786b20714a83958b1199541e80b91d5038a1e34a839125245253b491a82c721c1541ea8381c529da48d416390e0aa0f541c89388b8aa0f22fc8ea9017038a1e3491495071dca53d445b920506b24e147e195b7287e0c646ed543fa02e47541ac81c5270a53d445b878d2452541c77292051f8656dc7658319246a50fc454868b11aa548c11288c111863c148b78fa31ef9)) (q (ReplayFast.packedGroup 6 0x4382918c8d30582232c91887e3221a0b1ca828cb31ebe231445c8e6d26f653b494e948f290228dc9cc821b2b1640749b7820f119a48f446191f91d964eccac691f5118250f48df8fed03c62b32918cf5f118a39b4a7682c11196523c91881cb247a3b2c7d082c7253a520445c91831f764fa48b88b9f118633c4a828cb317a24dec15c82bd216e305ca83906315ca2da49d98d1d272e56348bd8b19118242ec46a8f3f1e763bbc8248553116e40347a2925f10fe364468791c71eae427c9da925d0c8a2c0496194c5259223346d28d47288a0f14a7f930d07da470a961d2c31e9228dc45c90191e4a47ac7a38aef1d363ec472a94771d162c24a44929f1e79427e46182c71172427ca5382c111963b946e381b124f2429499c85b50b5e0f0497782a51ec14036765883d10f2183c8064eef9ebe23149188e6d29da0b1c45c937b291e072c831917b1f42230c9d9929d290248f4765958d118242ec46a8f3b1e7e34746788eef1e9e4f129f4c8c529da48f47658fa12b1a4fa28c1cf5f118a39b4a76948f2462072c91e8ecb1f42230c67882c711724dec94e948120c64ecc68e917b2b1a230485d918311aa3cfc79d8d0f238e3d5c7a78f0b207a391c44588b72b4e47e493c88cd071253fc85291fa9e9f3d7c4628e6d29da0b04465948f2462072c91e8ecb1f420b1c94e948111725634460918322e242ec5bf937b22f60ae415e90b725863d24a838ae51e9e2da45cf88c32a0a32cc5e8909f294e28dc60b883d20323c94a3391eb1e8e2bbc5878f5d2b762ddc5b88ff1203e46dc81491dd1df6459c307922d245638846f98e4f271e13442dd84d5256e4232727cdf3118639547278e5324ee3d847418e2920ae49e28b3cb9f22ce40bc8b58f37118645e49338e9b275e51dc813558d918617e4ac6917928f548c67af88c50582232c16388b91cda4deca76929d291e52049188fdb1f42418c91e88c31d963edca0c88c123b217e4ac69359107a4cfc316926324b150664628ecb118642ec8c1941911aa45c44528edc9f6f39b4a768f5f118a48c47ed8fa111860b1c45c937b1f6e4ecc91e8ecb20c6431ca4793d1105e20c4412911124563f047b08e8520d2498a918cf5f118a431c73694ed291e48c477c934f27a3231449193d124794d3e7af8e6d29da4e629e8d3d1269d3be67af88c51cda53b477c88c303963e8277ccf5f118a39b4a768ef90396418a77cd48f1ebe2314863922d0aaa48c416388b91cda4deca76929d29023be446a90bb118218ac8c695b9273e215c94d883d295a083c91950bb918a42ec49193b69df32314a768ef910a2229444881cb0c1e3e848744fc191a63f0416388b89f833f046e5924526ba3d1446194b9118a083c82a8fe926a248ec46a94ed0442435c4609113117a4a644695113a48a52e4462820f222623348fc9017116e437415088cb08d2555286ed4b9118a083c92290dd02ea4f2446951138536444c1e095cb23fe22dc772935b281a116c8494dcba97223147a288c31f82083c8af88bd207a22dc77790491b963904466515f918a4a644694f379e6e457c8608c0e9e8b3d1445f9239118a234c86388bd292a452445c958d1dbe23049e693551de23a6ca43923d21760b0476591831c86232c7ec94daa90f431c45e94ed1cd94d5691c88c5229222e4ac688c1117e3b7ca4a888f26aa521c93a5149858e234aa4ad2390396231280ec1cb203948e6a5c88b9058e234a93ad2750c92497a7e0cfc11e1622e416388d29f833f0445e90c711a54e5e2e285c9272e48e2aaad55523b252527e0c8d31f82452280ec8d3118a22fc0e388bd1ebf0b1c8708e6cab17072cac55055839641529dad3b51ebe4972ae5c06b2b954ebe9d792c31e923d1c577901d16da45848398e691fc63f5458c9596a2c345847ad4f45a76a3d12736c2c71cda43927a2c859111d4036461900d1fb23d1279ecf3d2b593f067e091d4a3b347648ea55979e7a565aadcd5b923a946368c691d4a1d343a48ea54ada95a4752a4ad49523a9491692291d4a02f405c9994edd9dba47529acd35923a94e3e9c791d4a1af435c8ea4dcb9b964752839cf3d20e53d1e79e8f469e933cf47a45505aa0a4752ac6d58d23a94dbe9b791d4a2f345e48ea5481a902475285bd0b723a95036a0691d4a75f4ebc8ea4f0b9e1647527a2cf4523a940f681e91d4a0af415c8ea5275a02e49d292ed01724b93bc63c591d4a76b1dec8ea51f98f1a475284fc52b23a9529e29391d4a6f7253c8ea535b894647526e3c50d23a9569e28791d49ebf13dc8ea50c7917e431c76f82c711714a668ea90c725320b1c45c50c7a18e0b0446550c7a3aa431c4618f5f117e541cad38dc7114a4d6c3c590d726f63a6c301925ea6f747540e295a7058e22e47af95071b8e22946e590c711864d6c9bd885111223eec405958d1182529c84f923d29da043c07d91f90ea24ed28fcc8cd23f2117423488b702563bc47ee926b1e02535c14990b4a13f475486388c3058e22e47af958d118222fca8395a71b8e22944288891100e4d6c3c590d7213e0714765822d230e494c87486030c023a6c888905f0fae52cc4209250a4a7405c8ea90c711860b1c45c8f5f2b1a230476588bf2b4e541c6e388a526b61e2c428925328324a12aaac8b908d255526e3d01723aa235416388b9218e230c7af95072b4e) (ReplayFast.packedGroup 1 0x457c45e9231117d457e8af88bf2462234c45f88bd296e22e476f90e1038e4a7493e8f791196500c8f850e1a96e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110000000000000100020002020000000110200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110000000000000100020002020000000110200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110000000000000100020002020000000110200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 56, 89, 97, 113, 128, 184, 188, 248, 253] 0x2100000000000000110000000000000100020002020000000110200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 44 ≠ false
    have hv : Q7.OrbitH7.ext p d 44 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
