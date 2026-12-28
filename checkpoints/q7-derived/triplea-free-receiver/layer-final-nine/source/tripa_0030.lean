import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc3d802fe)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11f637270)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12c8a8)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14c8e8)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xdcdb2362)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x108e0a412)) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1a2334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd259d338)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13c8c8)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x181efc2a8)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xe75c738c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c69128a)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x11361f26a)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225449885) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xcb58f240)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x125e44274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf75e73cc)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1736df2a0)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12781e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1428d4)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10d613266)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1922a44c889) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd75a7248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1306594b0)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x102dfe260)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x2b5)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x156ea6290)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x118e2a26c)) (leaf 0x1d638c51863)) (.fork (leaf 0x16e2644b887) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xc7d8830e)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x122e3e272)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf55e3258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x16c6d129c)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13ae6e280)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10ae0e41a)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x12e23c44887) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd4da2246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfedf625e)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x188f0a2ac)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xea5cd252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14785e)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11562326a)) (leaf 0x20238468861)) (.fork (leaf 0x1aa2644a885) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xced96242)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x128e4a492)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x17aeee2a4)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x128820)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10fe18268)) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b446885) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdadae24a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13365f4bc)) (leaf 0x2023e4748d9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13225444885)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14a8e4)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11c63126e)) (leaf 0x1d239c718a7)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 34 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 12 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc5d84306)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x120e3a272)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xf45e1258)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14d8ea)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12689c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x13866927e)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x109e0c416)) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x2023fc788ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x123896)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12ce52278)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12f82e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1857032aa)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1468dc)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x18e15c23807) (leaf 0x11462126a)) (leaf 0x116a2b)) (.fork (leaf 0x16a2744c895) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 28 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xccd92242)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13b8c6)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf85e93d0)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1776e72a2)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x143856)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10e615266)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd95ab248)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13165b4b4)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1318b2)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x2bd)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12b826)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x10316d) (leaf 0x157ea854e)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422644b895) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc958b240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124641274)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12d82a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x16fed829e)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe05b924c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13e6754e8)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x10c611266)) (leaf 0x1f636c698cb)) (.fork (leaf 0x15226444885) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xd5da4346)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1308b0)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x18c711620)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x12a8a4)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x153ea053e)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x116e2626c)) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2744a885) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 7 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 54 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 40 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xd0d9a244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfadee3da)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x17e6f52a6)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe5dc4386)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14968b288)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x111e1c268)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdbdb035e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1346614c0)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x132834)) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf15db3b4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x14b8e6)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11de34270)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 18 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc4581300)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11fe3846e)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf3de0258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x165ec4298)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdd5b3364)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x13766727e)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10960b414)) (leaf 0x1f23846c899)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd2d9e33a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c651278)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xfc5f13e0)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1558fa)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14d69328a)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x113e2026a)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a25449885) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 5 6 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x121812)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x126e46274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf7de83ce)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x151872)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe1dbc24e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14267d284)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10de14266)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15623c4688b) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd85a9248)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130e5a4b2)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x103e00260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x2b9)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1576a754c)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x1378be)) (leaf 0x1ea394718a5)) (.fork (leaf 0x16e2644b817) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(start h 4 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 37 [53, 5, 101] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x120810)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a844)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf5de4258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x105175) (leaf 0x14f86e)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13be70280)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1338b6)) (leaf 0x1be36c698cb)) (.fork (leaf 0x15226444887) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xd55a3344)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13d84a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xffdf825e)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1578fe)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xeb5cf252)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15369f28e)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13683c)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x122814)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12964b494)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfa5ed25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1538f6)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xe55c3250)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1448d8)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x110e1a268)) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdb5af35c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x133e604be)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x106e06262)) (leaf 0x1c23646b899)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf0dda3b2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x15eeb6294)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1388c0)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xc6d8630a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x104151) (leaf 0x121e3c272)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf4de2258)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1696cb29a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1408d0)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10a60d418)) (leaf 0x1b23244c859)) (.fork (leaf 0x14621441803) (leaf 0x2023fc7c8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xd45a1246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xfddf425e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1568fc)) (leaf 0xc21741081d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x114e2226a)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x13a2644a815) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xcdd94242)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128649490)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1528f4)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe3dc024e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x134838)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x15a2744888d) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12581a)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13e8cc)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x105603262)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x63e)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xefdd8256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x10716d) (leaf 0x15b6af55c)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x11b62f26e)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644b895) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(finish h)⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf6de625a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1706d95b0)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe0dba24c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13f6774ec)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x10ce12266)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13222442809) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xd65a5348)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12fe584ae)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x101dfc260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x104a07) (leaf 0x18ff182b0)) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1546a1540)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x117e2826c)) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c49817) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 40 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd1d9c244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12a64d498)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1548f8)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe6dc6250)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14585a)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1358ba)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a626c4a893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xdc5b1360)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x108609264)) (leaf 0x1b235464899)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xf1ddc3b6)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1626bd296)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e635270)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 18 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc458123c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11fe38270)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xf35df258)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1656c3298)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xdd5b324a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10960b264)) (leaf 0x1c236464899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xd2d9e244)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12be50278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xfc5f125c)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15587a)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe7dc8250)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14ce9228a)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11361f43c)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x16a2644a893) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 9 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xcbd90240)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x126645274)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf7de825a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x173ee02a0)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12789e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x141e7c284)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd7da8248)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130e5a27a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1035ff260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x2b7)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xeddd4254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1576a7290)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x13783e)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xc8589310)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12363f272)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf55e33c4)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x16ced229c)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xdf5b736c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13b66f280)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x133836)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14e25c47887) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd4da2342)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xff5f725e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15787e)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xeadce252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1478de)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x115623444)) (leaf 0x1c234450861)) (.fork (leaf 0x13225442815) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xcf597242)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12964b276)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x153876)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1288a0)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x110619268)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2344280d) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xdb5af24a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x133e6027c)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x106605262)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf0dda256)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x15e6b5294)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x138840)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc6585308)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x12163b272)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf45e13c0)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x168eca29a)) (leaf 0x78070)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xde5b524c)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x140850)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10a60d264)) (leaf 0x1f236464859)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x2023f47c8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xd3da0246)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12ce524a2)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12f8ae)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15687c)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x114621440)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xcd593242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x128649276)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf8dea25a)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x152874)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10e615428)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd9dac248)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13e84c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x104e02262)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x2bf)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12b8a6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x10616d) (leaf 0x15aeae55a)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x11ae2e26e)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225c4a889) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc9d8c240)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124e42274)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12d8aa)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1706d929e)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe05b9370)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13ee764ea)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x10c611420)) (leaf 0x1b634c6589b)) (.fork (leaf 0x19226444885) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd65a5246)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1015fb260)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x158880)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xec5d1254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1546a128e)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11762726c)) (leaf 0x1ca38c51863)) (.fork (leaf 0x16e2644b893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 40 6 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xd159b244)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12a64d276)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x154878)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x149e8c288)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x13583a)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a625c4a893) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xdc5b124a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1328b4)) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf1ddc256)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x108a0f) (leaf 0x161ebc296)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x11de34466)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc4d82302)) (leaf 0x11519b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x139842)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xf3de03be)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14d86a)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x12681c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x109e0c264)) (leaf 0x1f23846c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x2023e4788e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x123816)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12c6514a0)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x184f022aa)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14685c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x113e2043e)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13a2644a885) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 19 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x121892)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13b846)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xf85e925a)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x176ee62a2)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe25bd24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10de14426)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c4788b) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd8daa248)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13165b27a)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x131832)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x2bb)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x157ea8290)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0x119e2c26e)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2644b817) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x120890)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a8c4)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf5de43c6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x108175) (leaf 0x14f8ee)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdfdb836e)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13be704de)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10be10266)) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444887) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xd5da4246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1005f925e)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x18c7112ae)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12a824)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x153ea028e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11662526c)) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a885) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xd0599244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x129e4c276)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xfadee25c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x17def42a6)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xe5dc4250)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x11161b268)) (leaf 0x1fa3746685d)) (.fork (leaf 0x15a2744680d) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xdbdb024a)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13466127c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x107607262)) (leaf 0x1b235c64899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xf15db256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14b866)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d633270)) (leaf 0x1de39c718a7)) (.fork (leaf 0x13a26c4981b) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xc758730c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12263d272)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xf4de23c2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14e8ec)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdedb636a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xc217428821) (leaf 0x13a66d280)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x10ae0e264)) (leaf 0x1f23644c859)) (.fork (leaf 0x18a25446885) (leaf 0x2023fc7e8fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xd45a1340)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfe5f525e)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1887092ac)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x114e22442)) (leaf 0x1c237468861)) (.fork (leaf 0x16a2644a885) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 10 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xce595242)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x128e4a276)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x106a0b) (leaf 0x17a6ed2a4)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe45c124e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10f617268)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a27446885) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12589a)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13365f27c)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x105603404)) (leaf 0x1ee35c69897)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1fa3ec3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf05d9256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14a864)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11be3026e)) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c895) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0xcad8e240)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x125643274)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf75e725a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x150870)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe0dba372)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x142854)) (leaf 0x1181fb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10ce12422)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15226448889) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x124818)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13065927a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1025fd260)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x2b3)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1488e0)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11862926c)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16e27c4c897) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(start h 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xd1d9c336)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13c848)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1816fb2a8)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xe75c7250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1458da)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x112e1e26a)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13a2644a893) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdcdb224a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108e0a264)) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf25dd3b8)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14c868)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x11ee36270)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62744d81b) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325e53f8c97150132564a48c95129533266628881199232ea662ccc1198a3342664ccc519922162660ccd5198220ea662ccc1198a20fa66ac83519a7334c37b83cd0de9334e03e86f307a61bd2668c85510be219a660ccc116ee20b2660ccc119222072660ccbd1982203265ecccf197a1fea667c7f30fea331e66386f7076e1be2663c0530de60ecc37c4ccb9986332c46a4cc3918e326c4644ccb9996332446188b310be330c434885710920fa437a4cc396e6332c65e8cc1192233145bb88c310be23144568ccd113221fc66187fb101a331c40e882d107d333645988b1110e1d3c4444cc7997a33046488b77116622c443f888110da21bc433885519861fec406881d105a20ec41a809f08121bda661c86f10da22cc45887f30fea028420586f699972dcc66588ae96e7228464988a29997332c6628cc9113a227c443888916e620f442c8cbb10fe32fe436874b10dd32ee42f886896e722244438749106933266628cc9108133166628b77105d33166628c91103d33166608cc5101d332e65e8cca998332f466087fc997b32f464787e8997b32f46078cb90fa61f543e587cd0f7a1ea43d1872d0f49332e6658cc1198a33245bb8c91110a217c434888310de21b43fe880f103e20bc4208859107a20fc41a882d103a20343fd87f30fea028c20686f6999333245bb8830999333246488820999333146648810998b330466288009983330464787ea998332f466087d8997b303c65e87be981f1edc64687b89997332c42f886a9997332c6628cc916ee32446478cbd10b621744238849181e1fac4008811104220c4420882f103e203c3fe87e916e61efc3e987cd07d61bd25b9c7b716e61ee2607ccc1197a1f5c3ec87cd0f7e303c3dc4ccb99962ddc6488cc9198a323c6608cbd1972210c42288351062208440887ff10021fcc3f587d70fb21f2c3e0801d0f461ea2662cc8f198a1fb2647c7e1191e1f8a665cb77199620ca5bbc8251932209a665cc911996208a648c8151922205a665ccc91996204a664ccc9198a200c40287f30fda1f845bb87e29997332c66488069997332c65d87f09997332c65f87de9997332c66187c89997332c66387b499972dac5b487a0999332ec66287ee997732fc65d87dc997f330c65f87c69987331c66187b2998f2da45b3879e998b32ec66087da997732fc65d87c4997f330c65f87b099872d9c5b2879c998332ec65e87c2997732fc65d87ae997f2d945b1879a997b32ec65c87ac99772d8c5b0879899732d845af8796996b32d45944cb7964e32d63868b24995332a45094cb399522842658cca9141d32be6548a0c995b32a45054cab941232a63818a06994f00243b5800a994b00243b4800a994700243b3800a994300143b28006993f00143b18006993b00143b08006993700243a8800a993300143a38006992f00043a18002992b00043a080029927000439f80029923000439e8002991f000439c8002991b000439a800299171c3c382872099131c34381871e990f1c14387871c990b1c0c386871a9907186c0054c818c32002a63fc617001531f630a800a98f717e40054c798bee002a63bc5f5001531d62f9800a98e717c40054c718bde002a637c5ed001531b62f5800a98d7179c0054c698bca002a633c5e30015319600585e10011318e00585df0011318600585dd0011317e00585db0011317600585d90011316e00585d7001131662ce800698af166c0034c558b32001a629c597000d31462ca8006989f164c0034c4d8b22001a625c56f000d31262b68006988f15ac0034c458ad2001a621c567000d31062b28006987f158c0034c3d800e15840024c3b800e157c0024c39800e15740024c37800e156c0024c358a86000a619c49b000530c624c8002985f125c0014c2d8886002a615c441001530a621f800a984f10f40054c258876002a611c4390015308621b800a983f10d40054c1d8836000a60dc3bd000d30661dd8006982f000c1dc8000982b0e9c0014c13874a000a608c3930005303e1c88002981b0b7c0044c0b85ba0022604c2db0011301e16c8008980b0b5c0044c0385aa0022600c2d300112ffe168800897fb0b3c0044bfb857600225fcc2b900112fde15b800897eb0ad40044bf3856600225f8c2b100112fbe157800897db0aac0044beb855200225f4c2a700112f9e00482a500152f9600482a300152f8e00482a100152f86004829f00152f7e124800497bb091c0024bdb848a00125ecc24300092f5e120800497ab08fc0024bd3847a00125e8c23b00092f3e1138004979b08940024bcb844600125e4c22100092f1e10f8004978b08740024bc3843600125e0c21900092efe10a8004977b084c0024bbb800a08440034bb9800a083c0034bb783fe00025dac1fd00012ece0fd8000976307e40004baf824600025d6c12100012eae08f8000975303340044ba7819600225d2c0c900112e8e0638008974303140044b9f818600225cec0c100112e6e05a8000973301c40024b9780de00125cac06d00092e4e0358004972301a40024b8f80ce00125c6c06500092e2e0318004971301840024b8780be00025c2c05d00012e0e000805b00052e06000805900052dfe000805700052df6000805500052dee024800096f3011c0004b77808a00025bac04300012dce018800096e300bc0004b6f805a) (q (ReplayFast.packedGroup 6 0x3214762c229052d3b0e14c8295045e3a5275dcebb1d5d3ac67588eaa9d831bfc7468c85026605da75fc07500fe3a5275ec6f71c4202ac03f8e8c9d7708243858e5b0e0d3ae61ed83e3190d3ade1ac8c849d6b014403c8e209d6708a41178e8c9d631c243bc85409d5f18d43854ead8d561c4a755c53f0e113aa636587149d4f388403c86f29d4b1bdc03a8ea3812202b2750c71306e20df414c4e7587e21bd273dce7b1ce93a7e21286f69d3b1ab43894e9b8e1207cc39881f69d3313a427686ff02521bf274bc08100ee3a56135826f19093a4e26586fc9d23054437d4e8f9a660ce46c34cf199e2097c0564e8d811e02546424e8b8e2216146b5867a9d13153431a4e878a9617f431d4e858dfe05e45cb817c9d0703c40728c889d0312442468c7f1ac539fe1b887129cfb1bec09481509cf7065427586fe9cf3109412f8e209cef06440cb87011ceb13bc37e4e738e221b5c327867e9ce315dc2be8c869cdf1c0405c81a09cdb1ba43534e6b849609ac14e4e69813636f46424e6789d2142a726ce4d0cc61bf2732c6f700a202a2731c6fd0272059a730c70b1c3618d272fc1f10e112e9637980271b6a2e9472ecbfb1911396e31c87830c69396607d8c889b270bf40d88d929caf395c1ad87149caf1a2434a871306aa1bfa72ac6af0e25394e388860d1ad619f2728ce4b0e5633b2727c67d0e2139366b583250e21392e3798b8b172a008a724c0b10ded391e17f83409c8b1c442c58e229c8719d43884e4184de351271fce1b1c0e354271ec5510e1138ee0b286fc9c730d043b6833e9c6f0cfc3884e358dfa2e345c481649c6711342464e3182f61bfa717ccc71c0538b638a86d90ca213b43674d33860634cc3884e2b8e12080c714c1ab03e1389e38a8189063a3512712c6f70eea1062711c7110c1619d2710c0a70ded387e37e849d09e6132a70ec1cd0e0d386e310861d191538661f983f90e31385e0c281a49aeb117c6ba4e1587520eb438c4e138e260c041b94e118df20ed42464e0f8e021bc42824e0d8e260d34705c3750ebe0dca704c1850345381e312861f191538160c881851b96127437f4e03891a1be2700c1630df937fe38886d719c137f637987311bf700943794df98b6a1a9a67bc7090e0e146467b4ded9bda2ab26f5cdeb15f537de6f68aae9beb37b45584df39bd62bf26f8c6f70b4237be1fd84189bdb2aa464f8aaa9bd72bdc6528af89b1311f46c44de984d6093414d4de783121bf40c4818503221bfc24e84c89b3336645604de59b322b0a6f1cd9915893786568827715a5377e38886e51bb619d26eec257042d376e32086431bb3052c37d4dd786960dc26eacca30559374e389821706e637465ef8c849b9f13a42864dcd8e16152c3194dcb89be1bfa6e4c1690df9371e2dd85b90e26099c3844dc5993a0bfc10b4dc3891a1be26e0c6fb0602052a6dfc1d50e0d36f61fe809d0dfd36ee38084250a0936e61b787129b6f0d341b84db583a61c1a6d9c403190d36c624686f89b5f07443834dad89ce14326d5c60d0c1e044a6d4cd350cea31bc3018c8a9b4f1c0436c84ed0a19369638a8bc1178a0e1a6d1c3730e25368624886f89b3f1be423f84909b3b167c2d48c869b371bec0948cf49b332af46508abe9b2f0c246cac64b0df5364e16282ac980b0e0c60283869b2319ec3884d8f8e2616ac3534d8d8b4a16c46434d8b8d9a1c526c4c4751915361e33c878d0ce93616027804b0e2d36066518d809b072fdc6444d818a4217a26bfc6030e1535f605d84290ded35ee14d875d052d35e660c8c869aef16f46434d7588c2322a6b9c6850d9935c63008609191535be0c1819519dd35b623b8481191535ae32d86530dfa0cac38a4d69869a0dca6b3c2951acb097c12d86f7076a1c226b1c457088e322a6b0c7130c821aba6afc3010612357635787129ab711442228c8a9ab3097414c4d57869e1a5438a4d5588b21be26a9c6ff0d1a100c26f4d5187121c526a7cca519113536118822b1909352e38586210bf618e26a4c14f0df5351e37a803d079e1bca6a2c3870e29350e166833e9a831bf407881669a7f1c0467885049a7b02e405e8d3b8a0a1c0269cc6ef1a6f02e43804d358e2219ec3c386789a67191418786fa9a632d745b64c97992e2a22697cc97150d34b664b8a849a57325c5414c95992a255a694cc9512a9349e64a89529a4b32544a84d23992a253a690cc951299332e66588e69987330c4694d1f9986234268eccc3119d346e66188cc9a33330c4654b7396e622b268bcb73115534565b988a89a272dcc4534d1196e62292664ccc91135343e6648898998b331443e4d0d998a21ea660ccc110a5342e660885099ab335441c4d0999aa20da5bbcb771055341e5bb88289923324440d4d059922206265eccbd1015333e66787f89a07333c3fb4c8f991e1f9a680cc8f0fc9303e60787bc99ff303c3dd4cb999721eaa67eccb90f5133ee5af879499f31c3c34c4cf78e0606f267ac1530df533ce37980210e46008a678c4330de933be286870099db00ac3794ceb893a1294674c1670df9339e05c86f507921bda672c18302cd338e38687110c860c4a670c7110ca219da66fc1a30e01337614a8bc10531336e38381ab0406073266cc7070a9a156438481ab0399335e38985ad0d4d3346385854d0c6532ee3208643029d) (ReplayFast.packedGroup 6 0x8c3795037898a1bf281ac6770e2140ce33f8710a063138437f502f899a1bf2816c4cb0df940ae26386fca05312ec37d50278d4e1c4a671cce30e25409629e8708a047327c2b85021870a1c5280fc1770dfd40761c58714a03714c43835019994617a280bc6a90e2540560d28700a0270d14388501186861c426c3cd870e21403e33c8710a01b0684380500b83461c02804c3750e25401e20c86f6a00b02ac37b5003815a1bda800c0af0ded3ffe0f987089ffb07d43844ffb81521bda7fcc0290de53fde01086f29feb18dc3854ff38a5e1c1a7f8c52d0e0d3d8663f8f609fdf1c2c10382030c6618143834fed825e12ac37e4feb873a1bd27f4c6031c9d30c661886230e313f9e29d87089fcb154c31d4d579cae355c37f4fe38e261b8c32086a69eb31c2c36d86331eb218d27f0c18303123f7e37f86870e293f765e88bd51d35393631386290e313d8663c8f609ad735ac7264fdb87921bea7eccca505793f5e38986e719ad303e60787d09fab25644ad4fd392b225727e8c95912bd3f3e4d689b09f9b26b44d94fcb935a26ba7e4c9d513b13f1e4ea89da9f8b27544eb4f3f9e7e27a27e1cf3f13d53f0679f89e69e7b3cf45514f3b9e762b2a79ccf3915e53cde79b8b029e6b3cd45854f159e2a2cba784cf09166d3c1e7838b469f7f25644b04fbd92b2258a7ddc9ad13693ee64d689b69f6f26b44dc4fb593aa27727d9c9d513bd3ec64ea89e09f5f3cfc4f64fad9e7e27ba7d5cf3d15493ea679e8aa69f4f3cec5664fa59e762b3a7d1cf3915e93e8679b8b049f3f3cd45864f9d92b225927cdcf3f13e13e667838b489987330c4724f979e2a2cc27cacf091671332e66588fe9deb1c2c3778ef49f27120c23c8c8a9f23034406b8c889ad70c7c6b587109f1f1c442c2867a9f1b0bc417a8c889f17146c2f44f899d1a05ea7c3cd33060219d27c2c6f704a602540564dc18df6052c6e08d330ce93e0e319870a9f0318cc3854f7f8df601fc6a44c418e2a310462186cc9efb0d043884ed99db21c2a7bdc58d0de93dd630686329ee719447274f719ee21bd27afc6330e153dc637c8f710dee3d7c1b385850afe163c2bc80b90e160a54370820904061c247b98f751d4e18cc75d86030bf63de637c8cc9092230847ad4f7784121c2c37c86331d7617ec7404ea78dee331c1d88ea69eeb1dbc38586e10df61acc2d183c3190d3dce38586e10cda18ca7b8cf5f06c63dc432086fb0dea334c1e3814b01aa1bca7b8cf5f0e161b843b786f50afe15e435985a7077e321a7b7ce1b1de93d9e6698f669edb169c75c4f6b8ca21c527b4c5b50d653d9e25c80e10295339667286fc9ecb060c0d24f63979232127b0cc2719153d7e1b1871104723d227aec3fb1b953d6e63f8c8a9eb3181c70d4f578e2a0d3437f4f558df2113c1d78cc8973f37045cf8d489ea7331c6644f5180ea32127a7c1ab0e113d361fa83fb190d38ae66383af076a38ac3794f4b831613dc37e4f498e220b2c19e4f4788a611346ec4f4583ae076c38b4f4386960e1a7a0c711067a0d0476c831d0c6618dc3c487149a1f1bcc0108725004d332624686f89a6f1ba469b4cfd8df211d424a4cb987963ae2752c6f71d4a02b4666c0991909323e6ba84ca999f3a5438a4b7390be2192665cccb1987330c5b98cc119aa2ddc6488cbd199e323c60787d10f9a3334379803f0f9533365b98cc119aa2ddc6488cbd199e323c60787d10f9a1bd41ce87ca96e72dcc662885f10c92dce5b988c11a2e22fc6668894981f303c65c8cfb0f261e4467e87a30e4e1e925b9cb7319923434437886d1a1e221c3a588889e7f3cfc37f8f410e0227940c389e29e7f3cfc38a89e509ea278a7a0c9e51cf6278a79fc9e51cee278a79eca9f193a2a8279dcf3b0dee2b241308ac69e772b246e38ac69e732bbc6518af09e6f2c043858ed915fd3cd65838ca716113c1e78386ff1e6a1c4c5a28d5716853cd65a18b451e0e365e34786fe9e0f2d1472b8b429e2b2cac78a87111e0e1c4c6cb8b2c9e2b2cac5968f070c861c4a784cb33166a3c24726ce4d0e293c267848f150e213cce094814e9e63097c1308eac9e5f0f046434f2d8dee02ac0538745052a0a6466e8bbf1e572f646424f29804e1cbc0124f279ad619446a24f2581ea03b438b4f23942a146450b4f218dfa2f345e581609e3f132437e4f1d8dfe10042518dca9e3738cc37c4f0b8dfe139c7854f199942321a78bc49f02721bf278acb33063e2cd2789cb5516ad3c4618e83429e1f31fc3858e3d1d5d3c3604880991a993c2e24e8dca9e132ccc6b58b349e0f2cac6998b2c9e0b05f437f4f03972e3212780c0e701c61c5a77fc0e901f2322271ec2071c793bf676782371c853be637d826d1df601fc77c4efb8df6052c67a830d025a321277cc0751d7e32141368ea89def01d40568b9702993bd6385860d1da53b8677087149de7211c1f288489de30df438a4eef8102085a776c8e908c623aa775c70b1db23b4a774c72f01553b9e384853f0f0214f2772c24f04b23212771c1850306061c38a86fd1dc319447684edf8e2a39347684edd846a1c4276dc6b10e253b6630782cd0e213b5e6478cce9dab04cc0a64ed38c721c2a768c6cf0e293b3e11a82949d9b28542928a169cb7396c3854ecb825233d2764c6f71d1a321403a80ac9d8f3b0c12682571d2a))) (q (ReplayFast.packedGroup 6 0x42b674a829aa15717ec3268680a15329345248a6314be3f14853cf3f15262a4467d8fd315c63efa7abc4e709da3d5a852c70b0bf63b4c851cc75206942861a48351213f1c5427486fea13b2fd4644509b807a1bca84cc54b1fe13fae01f8feb0de5425e039807b190942562bc8c86a1270c8c7be50919d2a353414d508f8472161c388508d8dea0e8473a508b9486297265eca4314b13f2e50d8a2a9a0b34145184cab943628c26facdf519553f067e08caa9f9b25fc7e64fa79f4e3f2a78ac97f1f953f567ea896c9e6b3cd448f4d1b920a247a79bc90512493e9646e88ee9a33237447a4f099e123462688cd111a313ebe7d78d059a0a3eb67d68df59bea3cee79d8fa79f4e3e9479b8fa19f423cd679a8f9f9f3e346c7848f149f1718147c54cf1884a33c2784cb731e113d967b287009cdb39b43894c0f981e32f2685cc0f1a1533066078cc09b2f303c6cb4faf981e3eba682cc0f1a093eb66078fac9beb303c6fa4f3b981e3cea7d3cc0f1f4d3e966078fa49e6f303c79b4fa1981e3e8279acc0f1e693e7e6078f9e9a37303c68d4f15981e3c52784cc0f1e113b5e6078ed696e7303c5b9507d981e41f2844c4fd0d3d421e2e48406a10b18c4245508385f60bb2840c32f062941fe1ae81be998b0d741744cc1998233126cbccc110ed41f6660907c9a17342c6cb4ed79dae21ca65eccbd10e541f676b88789b2f32f443c4b73997a2dca7cccf9916a132d658e8cb49a432c6c65a4fa39f462c4a7dfcfbf16253ea67d48d209f7b3ef46904cfb9f522b6a680cfbd15b5325e5348c969f3b29a47ce4d0394ce3e72648ca3d14a1341e51d8a509f6328f45294ca999522892656ccad14493ede7db8fb09f373edc7cd4d999b323e6a5bbc977131d3e5e4bb8990992b24bc64a4ccb9996245a68bcccb122934366868d16998b33147cb4ed79dae218a65eccbd10c534265a98b5699ff1e8c67f4cd58f4a33fa7cac7a31f293f463d28f949e733ce45884fab9f563f42690cfab15b93f4e7d58ad69e7b3cf456a4fd19e7a2b6265eccbd1099330665e8cc09daf32f476b4f9996823e62783cb3f1e0d32d65918cb4996f2c8465b4fa395d23e8a7dfcae71f453ea654b8fa89f7b2a547d44c9794fa325a7ceca7b192d34be53c8d2e9f8b29dc6974d2d94ea34b279fca731a5934ae5388d2a9f8729bc6954faf9f5e28b2682cd0514393ebe6828a18995328146544cad940632a2659ca01196532c64ff8cb0995f27f46574fad9f5a32b2655c9f9195934166828caa9f5b34144fd4fb193a63ec27cdc9d11f613ece4e78fb29bdb27347d94fb593963ed26fbc9c91f693f1e4e38fc69f9327147e34df59bea3f227e0c9c11f9134166828fc09beb34144e14fb793563eda6ccc9a91f6d3ee64d38fb89bcb26947dc4fbb93463eea6f1c9a11f753f364cf8fcc9f9f26747e64f3b9e763f3a7e5c9991f9d34166828fca9e77266c682cd0512f93e9e4c08d059a0a25aa7d2cd0512dd32564a38c949a5325146944deb928634a2693c9411a4d37ce49f8d269a4b24f46924d239276349279bcf371a453f5649b8d229a0b34147ea4f3792723416682891c9f432484682cd0512053cd64838d059a0a23b27cfc8f11a0b341446d4d1b9a0a237a68fc8bd1a3d347645d8d1c9e2b3c5468d4d19916e346a682cd051a313c5668288b89a2f225c68b4f97912a345a68ac8931a29344e4488d149e133c246894d11911a344a682cd051a213c264478d059a0a21c25b9cd0510e933066608b729a17342c5b94d0590c234144254ed79a0a213a607cc0f1dad34c65ad8d3099ff1e4467f4f958f2633fa65accb51f2932de65b8f08996b32d47cb4cb7996e3c527d1cfa31f3d3ce679c8f349f473e8c7d04f399e723cda7d1cfa31be53ce679c8dea9f472bb47d14f3995d63ce27d4cfa91f493eae7d58fa69e7b3cf479d4fa99f52378a7d5cfab1bc93cf679e8d989f533ea455d4fab9f562ae279ecf3d156d3ea67d48df49f573eac6fb4f3d9e7a37b27d4ca9d1f513eae54d8faa9e7b2a6479e4cab93ee32aa7d8cfb11f353ece7d98fac9f6b3ed47d74fc79f8e3f0a7e4cfc91e7d3f067e089bf1f893f2e4cb8fca992b32547ce4d299a523ef2693cd271f7d34966928fd09a47348c7e94fd59faa24d46904d19916a3462688c88b1a2132f665e8cd49a0b34146844cbd997a2dda682cd051a0d32f665e8c909a0b34144048d030f9e340267fccff19f61e9a72bce571b2d41ee11b8f7b9ef61c1a83cc64320ef34cc389507596b22d6c6984ef984e23be27c5c45b1f1541ce319870aa0e318cc3854e79886639e2678ccf10ded3a0674086f8a0df18cc3854da99b521c42777cc9d1ddd3a9e1da8ea6a0db0f2437a506b9e661bea7bacf750e15364e6518d929ccf399c3804e8f9db23a3a744ce890e1536b66d687009bbb32746ee4d439a861c4266cc55319b13ca679486f2a0d3053c37d4e399c721c42833ce090e0137f66fe8cec980b301438a5065991a00ca831c17f0dfd41860bc86fea0bf326c067505d82c21bf282dc3830e29416627186fea0af142c3805055892a1be2829c4930df1414624786f8a09f124437c504d8a1e1c02825c5090e01412628387009927324c20e504789b61bfa822c4dd0dfd410e0e78706a0830cf4388503f8d921c5281ec6c70e2940ee01386f2a073) (q (ReplayFast.packedGroup 6 0x12bc82c5111979638ea887c8eb1dfe23a2886ca35149229947e28a9319f63efc5718fd315223cfc52f8a6114ae295452281dd145e321451481c7144d442e5688ad304da09c4642510988ca322a883c5171fcd44163438e9ca20704bc0949046a20304bc0948dcaa1ff2c5c7c68b1498831c54388864f1882364287ec715030a1bfa87dc6b71db543e61ff83f7190d43de6918970a1eb34847cc50f3942a06b450b50f19cee402a877c68b1ab9398e306870a99d733ac73186fea1db1bdc7469002a1d71bf475c8c87095240ba874c1a91ba9439e2438485191543961e386f69c3b36d45e18e1ca1c71c1c1d783b50de61c24870c03d19b5437e73b8714a1bb246c7c98918a1b70f1c05c86f697131bec37e8353025239f467a830b061a3a0c6e48ce917122f3c64250d9833e34ea77cc7cb1fd61f3278bc9671e2e25a286bca5714aa435c29a87189e432c5c7038b14986323ac07988e89aef16fc6bb4e2d81120214642506f9c7a3d7a6e8cf67199142de82a8cfd216d35b61d58d6d20a53c46437809710d9435e52b853914a9355651481c5144d38a671487089dbf3b7c6aa86fb0602435c6698dd8a1af10c43858433084a1bdc12f8edf1aaa1bec1808d931ba638f406c90d719923c44663822b1ba13bde03a807f21213b7e3858d550df610c421286f704be10cc38886ef1dbe1be406c8ef71a660c2c18690a30e0e2dd483787151c5a18743108c1f0de601e47108cc7209e3de46108c671b5241ec6184e2d8e2a1bec37b825f1aae38b437e8f211df23aa2790c6fd17ae42842748e991d061bfc7648d6f1e4141be37d86f704be3a5475f9003172e33d277bcd550df63b7c06c870b0df21c443778431084a1bdc12f84331aae3bdc6ec807900fe1bcc224845b20de1c5470d8e2d0dfa39f437f8e9109d23fb476890310c9a42da837c7111d2a0a645ba8e3d0e0e182c8374c1f8892116c70d4f6f88a211147b74c239846307c8164edf8e22435e6aa86fb0e16435c37984330862109437b825f1992331c76f8f2ca1af109437b8e2f00f239e286acea71c05434e71e82031ebe434630587069bff182c6ff50cf985240da866ce831c01432e3288f1e9def1bec77b86f6a1933ae432c8f1ea18f1be423e904e9ba3355437d84250dee097c2198e79200a01d403f8dd0a0bb1c1c1cd85171fe13c76801817320d1374e14a829917ae353284bc12b19e9364e37d86f700ea400c5cb90689e5f0f447974f118536410476c8f5f1efa1b741bc87149dbf1bbc71e86f91dd23d7c384860b04061c1a809cad1216a2b4a785c3b10919355621286f71aaa3c2a637ce4318de3642785ce2f1e15428e38885891c453c2e6698e789dd30ec470150b58b8e42d2792cbcf1b9142ce16482c31911430658b862b162936063018d809d9f3b3c3834d558862109437b825f0866355c6aa90c1194642cc17e82c70e163c9437c8455088e1bcc7748bdf1e162fb485186ff20261c5436e8edea147097c04790a31a9a01ec6e24f0b97be0b1c6518dd51b7206ec37490a30dfe404c38a8edf9c3613a476f9010a027404c7868f0b1e221bf2809c29b06f2404a792c70b218242cc16382fd1aaa10cc21884250df2115422386f31dd23c9438482e3036e3752792c6f70dde328c7928e3d1b261c1c3058f5e9b272f7c37982fd1946097c11a803d03622dd46c98e611e520d9438a8b9504de424484b8c9d1ba53c963778f2517be097c6ab8ecf052a0a6438383351e1a3534305854b1e162e3c5cb863b1c76386c77850a3811e3a346a6829b1796404a859d0c11946355421884250dee097c21987110e161bbc37c8455088e1bcc7748bdf2166331c02887091e4a368437f847d1ac6428c383803d059206c47bb8f291c3a33745ca822f1909428e85187109e4b097c1a687151c363c94678ceb319e12dd614d8759053130c67af8e3d052942ce7748bdf0e221bbc21884250dee097c2198e791e5a2e2c03d90971c7a42cc383860b20dd33c675d82949dd3109437b825f08663ba467850c1884a1bdc12f843319a6400c71090c10e161be466384250dee115437980510e12368422b844708622f7c6aa825f085a10cc2108d57186238f4862871506920d3437f90bb1b3e358c6528c8916ea3c7482e8d4d172e2e5482f505d8dfa0c745ef829b06fa09bc82e8c8505fe37147a0801f0dde36ac7af4f1d869a1bfc2188bdf084a1bdc12f84331aae3d5c785849d1e3a3c342018091212232746e28eb9190e06bc3328707099e17f45d8cf611fe92dd65ba8e8317621bf414d8f0d1e15431636e8e1b1d5d30c66d0825f1d9e0a5466e870720f608c42a58e8d0dfe42ec23d8d630bfa3fd463b8c31072e3fca861c6dd19dd3a1e7b08e9296eb2dd485e8e8301163c2c37e50c18866109421886f704be334c7108cc720061c4438586ef0df2115437980510e12368486082951eee3c3c3838d632147182c2c490a31d0d4306388907b218242946b150c19b4242ec63f86ff1d663c96383860b0a9618ea84cc7070b121c1c28b860b07364262780cf011e4a322285fce8320bb2e5c5c7905ca17b013c7808c8901ea03b46c250bb88fa368285cc657201d42de23e8c8aa16b171464350b38dee097c114870b0dde42b438a8e611c7a0a52858cbd7190942be5df8c84a153295c29b8a549a0728e451a8d032151) (ReplayFast.packedGroup 6 0x1c4c37b86f51cda169c1df8c869b37139c27486fd063a1c52673c6f50742334c73a8e9d23a61c4438585110172339c37b91d90de645b41e58cd3060247d46af87131cda10542d38cc9209e3ae48ad84d30dfa366c37f520d99a6456c609c4b919e93a7667386faa3a71bd41d085891cea3064669861323a602e467387130dee1bec28891d907961bcc06a8cf51bb61a0462584bf190e1bf42d381291d3a1a3437f51159b1a401a8e9c6f519a63dd437d8ce723a60f2437986f723be1c242a5870a9eeb3dd4385854b222a1c2260ecc1d199241546098718a22b1bd42c48cd30c261bbc7c3911523b20f248b686f2a22b1bd42c486130dde3e1c37b826519a6445437c8f471992331c05c8e20a22b1bbc69d4c09974230226f8cdf1222a1bda905c30d1bb93a8e75186f6a4133b6419c8e4298af1c242a58ee71fce315c2898c86a40f39dc0c490569a3f155c2a98294992b1c5432785c70d0e362a7d7c6e11c3618f48944ef984d60a6a853ce3d0a9a0a528e7cb0f239e429a681cb0f239e340a67dd1cf161e33ea886d1cf161e44327d5d1cf1f5547368e68ef91f5d3eb68e68ef91f593cee8e68ef91e753e8677c91cd1f413e7e8e68ef91f3d345e68b8c94981f3be46074d0b9df2342a76bcef91dad2dce77c8b72a0fb3be483e4d19a39a3462784cef91e1133066608d1e9b2f3be46cb4fbda39e3ef2682d1cd1df234127d4d1cf1f513e8e5878fa29f4b47347d24fbf961e3efa79ccb0f1e7134068e78d009fa7473c7e94f3da39e3cf279acef9239a3cd27d3d1cd1df23e9a6facef9239a37d2902d1cd11c1480e8e688e29987330c47e51a5a34a1bea900cba7191147f62a991fc9de31bb437786d705363bc480551ff84c2097c81351fd8aae152c89c8294a3f73d2c08781a6a3f308e47bd51f79fda04a474c86fd0ca23ae478f51f5a0f20c2438851f388ba037437951f19cee1c5427684e90dfa35bc37f51ef9b121bfa8f6c0110e2d452e8a5870aa3d7081c7f78f611d5d47a669986a51aae368a8f3c2031c7a3fc28f2c7110af2196469a51e38da61c528e4d1c90e25478623d84730e31477e02882651c41465e66383b1232e38828eecd6b0ca235428edc4bf1ce9360e38a8651207d30266048d82a3b30f1c37a50478dfe41143be9046a3af3ae464386591bcd47561a48c88a3a70f3c37a519ba336127437d51d18e0e33b481c8feb0a323fc2686cfc31a5632f68b98cbca36f1c447a48233236d32fe2d38ccb8d1a3ab27f6c1351fda1bfa68bccc31a2e240466588e90ea623aa660cef9198222244438cbf1a1945ce535917314d9473e559907b1569330e66191cda39a1bcc46c80dd11ad473637c88d908ba235a665c8fb199534366cb8d0ca2d723ac23288e8a1e743cc8b58706a397112c2238cf4a3530c2c8d45113a2261bfa8abccc722ad47261808db8a38f194469a51c5822a1cdc08b51c3813210046428c9f1b3947062748510a37f19447c751bd8b0a163c8cf51bb908e38b442451b998da322a84ecc07213946de1168c84a36b28540d98a169bab06c406f8dd49f133e2437f51b39c5a39d28d8c083010e32128d7c71304ca36e28d6c11b0dfd447e27385109c53331c7108e29223d46ae19d8e42a353035c874c2c921d1469e68d8fd4a34b01e46ec507d90be41f28d1cb8f1c75468637981ab1fed467e101825d0529467664d8c8aa3373fb424e8cf4a3331bfc6c49030a12f034484b519784ca1c227a5ce771e9546560d68706a3270c846745191875e11546645167858e459a8c7c131231b034c67a4c1b9836401a8c5c11b20c146267c68d50a30f0afc18c8e3699f728e45268a631f8a3e745498cfb1a063efc50f8ae3195e3f4c7e48a911f9e3cfc4c18a5f12e229246918a33124628a4513852921b945e62da91790e1146165148757144d460e50a81b9142d4606380917f8312402a8bec183201545ee43783fd10d943de7e489231f9e43dc4c15179840645d28bbcad115a609ec13c8c84a2eb44ec2d68294a2e7295c3ad8a549eb331947ac517188fa11d42fe8605191545be87686ff0df641a47528fed1b9545b637d80d51bb144f638483b1227945ae50a851d142d36be82187551b5d45a652b8a5503c2076438b5167858232228b2cea918ea362a8b1c5ff0c0e322a8b0ca290386289a67fccc72276455a7cacf95071a33fa8afd13b22b14576746914e97a71be48928cc91c2239245e98ea6a2b7114c37c5159a24a33248abc4171c412e7637f8cf5203e2e7408e91559a9e3e4a8a9ce210e9602ca8a8ce491c422e5c8a4514f9c921cec801514d9ea638825e9cbd31e05452e70d8ed2a29309441318c84a28f061438a51459fc2062c88051438a9644e28a0ca5703be295289fcc9b1f1944d61ff9134a27b1c242a49106a277371c2db86f72273097438451378ca2393a853ccab149629947e28fcb148e298485351359cd20fdc899cc9f190d44c66528f90a25f036406a911f19913e2e6518f8aa25b17ec32b8e4ea25717ec6c451298e261a1c6ae512795a2170c5694c0198023ff2892ccc71991448e7b09054a2431c4c7f08d5ca23f0ebc37951139b12444c645511d9e9a411288dc12d19e935d66ba86572059446632690329e973d2c38a510988ce4422882d1050e25445e52b81dd14a944561e283d9190d444e37f8f4d190e)))) (q (q (ReplayFast.packedGroup 6 0x296a930c6f70e261b9437f926124d747fc77290790c821bec03a926aa4c31bfc66990eca4bf497c38552579d7e376a785c0d501b23c2c379525f8e26109437b843124be1c24219870724ae49848fa864124ca1bcc03c80d51bb1499692f8709076249943898425086210cc38390b524c218f437b86e5199211749348c8b24ce413a935c13320d149a63898425086210cc92b86e50bf649a438984250dee10c42198ddb1d7e0a5a934c2091f05499e6408f0f1e620a52932d25f0e12499437984491e154996212843108661c1c389925f0e12495c93091f50c8210948d286f6a4c71c4c2d18ccaa4c31c4c92b86f70dca47fc14a82091f061c2c30185fb1d763a9c7bc50d59ac6435292bc6f70e261b9437d86411ac247fc14a82091f061c2c2fd8ebb18fa358c6698e2f1c4130763458c1ca16b1c4c37290b50df6190481387151ac21a0c21284330dca190437b91ff19a6455c6648d4b1ac542d638a871324be1c2438384250dee10cc37290b504121c2c7c186030bf63aec92b86f300f203546ed91ff1d4e3de292bc3b1183e380a85ad0b5086610c414b50b5a4be1c242128433216a495a754c64f0af2364292bc7130dca1bdc8ff8715248e1bfc7538d5d204e313c2d791f70d06495c03c86f30dca3324224845b1a96322a92bc7130dca3574341925719921b946a58d62a4af33d406c8cc8a16b1c5438984250dee10cc37291f50c8242d48f8850109da13a474c86fd0dfe494c92b8f311d4e332292bc4250866395c71886e50dee19048fa8cbb1efe029492b50b58e261bdc38a863f216a1a1434386ff23ee32ec754807907621bca8b2ceb9206d3aa632091f519763a4403c86f308ba332285ac7130dca1bdc38a86410c7a18fc8fa8f311d5a3a9c2d190b51d5245947bc50b58dee42d492e807f200641a47f691f71b96100437f525f8e0e10c421286f70866467a92ec27124b9338638a86fd0ca2360c6708d911b1640dc636863d0d0630a464550cba1961bf292ec26d216a326464250318dfe1a1c818525b879e1bea75aceb50ded495e37b8cef1b4e47c42748e9924ae1bfa92cc6f301aa014401e81ab00f23fda92bd1111d923a345eb8e30a2232f3488852558e26322c3418d5ca4a747cc73e514b8e16182c8a552518dde1412870d0e10e0d47e638891f92081493e5c78c84a49b40b4625902ea497161437a5249a14e1c2a923c6d52251491666380511992116c3795243a0822f1480852419ad60574815523f8b5a1bda91ec3070462095491dc1b51ddd3c6e66383af1e3548e6437886d22f639a437f5237863240428d3d0dd2436353a7e3cfc91f8e26f478a921f234d36f64378dbd10d948d65708f39163148163798cd500323f4268ecd1d240948ce08e90609e371bdc05c8f1aa4632e6481c522f83721bca90fc91b08fe24627d4ca931f523f4c90f5229a45228a2916c3cb190d48ae0998cf4a07700dc006903aa45314a451352278b121bd2912c24b04d60a628d2c6fb01aa4692879c12b19d1460e8c190f30de5488e03b8c84a4433ea47d5921f95c63efa90ec8eb221223a260ec6fb183a322a60ccc191ce93c5e4b389691e2e129437f521b9236246490cc47f023a1bfa60ecd63094240a2823c6ff0cb2195c7a68d89208d304637e902f0efe40aa619c6f50ef639d2906cae3196a2b8479c4dcd972633a28fdca290a4e289a7a4c2351e91339e67386f5084a10c46be91fb0e153c661ee8f18a3f71bdc909854b22861c2479686f9198e0144379844f1991485e77291ff00ea485a716c25923fe3a343248e2d1d71485e8fa8dd8a41f08ac13782969c5b1bfc24e8d5299cf339c71686e90e15374e388822b063638da709ce57202d3c6e12e8f2ca3c34784827515b8dde1c2a716cce70dea38b48ad86ef0e15456e0cf8cd30df21c4c8ad86fb089a0f2437b825f224a38828adc711033e140c389830122b6484c2e88f1b1c26355c6e9912519923cb4206920f1fda04cc6e54f1b8df2359466451238dba1c52716c71319ce484c37a8cd30e161bbc2a9854b0dba1c44384871504b638b414c91230df60f2478d51239c260df40d34e2d99a602e437b83c9078e1bec379830122d93c6e7108cc71e35457e6b28ea6a4233e4c7604ce78df21bd467392110df6457c2268cd307921bdc12f8e21198e33228afd2110df6113467386f507421c4c8af86471c5a11c48918e5a9c5b18443854f7584ba38828afc6fb07921bdc669844d0e26457c8135215a3ea0c0481352118a22339c37a8f4b24221c4490a8f750e26334c0d381091bb548469088f4b19ce484c716870b0aa6152c1188709242e334c0d3810902a938b637a8ce7242238b46698f4b034e47ec6e683470c263dd46b587130212376c3404dcda3f641028adccd322b538b68fc858923f641028add15b0972376278cc3e71e3238b2908c6f523ea48541838ce7074248448fc8e751b9a18443854dcda4261c2c6e685530aaa151c3849217241a11c46198c111839485e74c8715242e04b409986fd09ce1bfa90bcd4d1d2a092c14c52158e22184c2c48e42a4234844909ce3d0e15484667391f50602484437b871322ea409a908d1fd0e153a762e7829499cf02e46738e9ca41f334c1e48d489d3b1bdc37a8cd307920f1c8e9d16d0de5339e67386f523a63a7438880b90aee15f418091f50e16) (q (ReplayFast.packedGroup 6 0x72c5c290650e2d2f365ec8bcd249d399e18087111a661c2c9138e22979f2f3c38383011a661c2c38892271c452f3e1808711179e436482b8d7d0286051c1858d331cce1bf428890a125821c2c7298e8319d1399e7ab8510a1b335f486c5057a0ae399c86f52c19d0647125e7cbcf0dea3b7c8f88510a57f351c0884bcf8dea1c2c1808edf0a222f3c37f84e90e2a42847ab86fd06c2050c1858d3321461c1c7418ce91d160de45ba4bcf9dbe14447ab836102860c340a4830b06a21bf47418ce91b922f3c1e490eca57b080c14a52bb84de0a6a95cc7110ca21b646c84e77832a39dc37e84f70e294a2e01e928a9d9f38f42a6854b1d9d4ad66e3825f25694ade66392451b12413a95ac6a70e253bfe940844d19e9399e0ce8d7d0db2399c82b86ff09ee065437e5109a2123bfa959c19b23e233ba958c713069609346d150579afa067482b52af9b363c7a7efc31d02523f7a920d241241d4ab61ce83a30de600f438352ab884a1442954c70b1c36180c7af52a78e220b2c71b50f58e2a342486090f4a54b1bec094906b22773dfc7a8503d846a1c1c1d086f49b171c546c587892079371e6e3913b0ded38561f083df1c2944266539108a54703448b352a18df20ed4701529f863a3c7a831cf0517be418a94eca41230a28fa94dc6110e0d4a667af929798da3aba94acb971c754a4e37f8c610d1646628a4c6f71d7a4524131807522b94a466be8501251f3d2c8054f5d8dfe1a347ae528d9d1a321437f80910d0e13a46e550938e2208ac849528b85960442911c08124454a2637c915f199135f66be86f4a13f0d2c1a9909ea32f0ebc8cb4e4d8e2a393438c85c1207d4a1e85b86fea50b0d348cc52838c163d7a65ac25f1b45475682d9021064e475267dcf2319f5456689d91589dfb1d6477e4f399e7232d2661ccc31225480e661891099833304901528188ba1bcc07084590df544ee89d82690e2535f62198d7d0e012e261a88b88a17b012c85e4faf9f5e1c4a8e1c0912385465e8cb86f6a14b429438850b7a16e1be26b6cd6d0df14316862870aa4b7496c38a527f87921bda81dd03b0de5491e92387129c1338243804ea99d521c42928d2510e0149f61e386f4997f32fc3895097a12e1bea8efd1df0ded48261e486faa31f463c37d5191a3221be28c3d1870e2142ae36b90aaa17742ec37c4ee99dd21be283cd079241146a617191a8a29f453c37b4f959f2a1bca93dc6ff030a0d3478252798c1a361a86bc6871b9540c65228a47206229028e7ca6b1956292c5328fc50e12473c7d48a29144e2a4479f8a5f2152435c2958c86a4ef13a490752758e2649ce3698eaca4e3310c727525b8326496a791d1831e461c22937d1f506c6395c6ae4d95846a36a28fad1f51b2949b638084310e02139c82b52699ad649a2933d10119e949a672b86b9241d3d4e38084311a7544fe89f8e06a41f1c5473b8d44a37f46fc3884d9d8e2636748134d7992ce3fb44b4515da2ba1bda866d0cd0df949369268d79205d45be38985a3204d496e18e8d50a4bf1c4c92f926119a61094219925a9ff31ca47fc525b8dca1bec32086f724b61bcc8ff8e2100a245bc38452538e264984212843324be494c8b78708a4af35ac19a8d90a4a71c4c37286fb24b61bcc32086f723fe494a930d25f08621094219926124ad47ce1cd83a31bf9495e389870b0c161bdc3728f832426450c9358f2ca4c3498438a925f0b1210c421286f708661c4c372870b22de182c3848f8304ba484c92b82990de63afc8f98455241e377a818ca3f230a3f2a78dce951a89485e1398716a41f1bdc6708075241e47cc6ec921706760a52670d20f1dca0a5414c826b1a9947de798827d1cae3512764c6f319e63fdc81c803916f21c5a8d1cb97234545be372870b0c16152c7c1526b998e332292bc6f704ba3ad2930c71324c21bfc92b86410df649ac74c8fed02520fa4865526b8c8241e46699068a19f1bf432890cf219541466639050a4af497c38986e51aba162492b86810d6e396a92bc60b0e15494e37b8cd300a23882930c7130dca1a1c6ae925f084a49828a5cc771fe5498638986e50dee190431e9079234a1bcc93084492295498631e90551a96362292fc713084a10cc92f8707045208bc930871524a6495c32090790dee1b9493586ff0d0e13a47988cd322dd49ae32086fb0c7e41e43848715084a1bdc21986e524d63b2465091f70df63c2c74852578dee1c4c37291ff24ad494e93087150e0e497c1178229084a1bdc219825d24ae10c421292610e0e497c11782290eb208d42c7843324a61c4a666c0911999494e37b86410df6496431e863f20f2097438a86e51b2632149298cef19c23c6c0948fed0dfe40c48528d889e373a4422e8f1b1991494e37d84e909da1bfc37e8ebd24a63d4a670cca10e2a1bf475c90cb19c209b45ba52578e26491c37f8cd321d94986383925f0452109437b87130dca498412e91ff1dca1c2483c86410df601d47858dd8a4c31094218843324be163c3838229045e498492b9268a08b362482290590d16129c64552578e2618f411a86e524ae429485b52578e26190437d86f723e6495c5ba5269884a10c4219925f0b1e1c1c11a8229045e498438986e518de390c9348d8924ce1d647965267998e413a934c6030e1542d66978fa91522499679f8d2d22e6) (ReplayFast.packedGroup 6 0x24c468b4cc39982330c47b920318621bf2901ccc1198623dc9018d799dda240278bcf171af21bea791cf230e0e460c7668708a5bf3a545ba4fe98e221b8431e8fe89b6f36dc38952dd8402081438b4cc1998246d64598d7d11613b3676691b50de536ce37f8cd307860f548018db31b954b6e1e486faa0a3097c05950d78dfe13c486b52d1a5a2414296cc7130d163ab296bccd500363f4296ac0b904ba3882969c4030dfd4b4623a86f8a30b28e45268a4f147e461451952359fa63cf45719234a59f025474a8c850636351265accb50e2549d67a5825f24ea1c5470281850122354c8998ee4a1fb1a3434290fc9f071c2c3748f829dfb334c77e4f5180fe3d42966c70b0a963d7a965cfe10d0e395c8c4d1890e2948be28e922ea5931c54095812d1f1a3a5480e52c78df20b8466492c587621c22961cc671f01437e1d78c2588b63322616cc2d184a4152927ccc91842413a8f8ca8d24262a2a857ce35215d2e163808d9b2099353e08d8d4ea1cf35ac3288e36a2bf0b2c8af4ea582aa2ebc67a4efd8792376286ac0d31911457e8af870aa2cb1bf432c8c3b186e45928afc5530e0d3dde6b58ed90cd64042869d0d30e1530066008e5e9a8f4ab43bb90b6a55b413c6648c691b114a0694086f8a1df43bc3894d1f8a96347c12d8708a0cb0e8c37a4e3d945e3cfc5258a5e9a673b6433790409b9313a4288517da2fa1c0283bc7130dd6409a8fad1f520ed43de37f89bb243e43da5d7cbaf0dee372438080b91a6542ae6398e92a3af06248eb86fc979f1bfc6c48bcf233134ce5d78dc90602052469990ab0e221bdc925907b04be1bd47108589257a331c38387091c7a19c48324e3d8e161c44925825f20f60a5471e900b0e023d7c7fa92ad0cce1c54704917f0dfe387c63c8e80a1572ebc6e483010e220524699870b0df234d48558d470ca21c5470486ff1eee115c22a8d890de636848ef915f0e113dde37b825f224a38826a3cd3306021c446e487010e1634d485586f9175e1bdc0a3814906161bf48bf87150dae361c7118d470e0e3ddc3849259232e33227bbc6f922be332295ec58520f61624383825b25792ebe1e486f49a8f182c3838d6308aa329c3798e83007a36aa6b7cd57069a372a8e5c5790de9370e66383af2343426c8d052859aae4a12855c7012156195c6e18714a55b1c043888d8701721c2c12f907b0dae49247af4f738dae3dca6e1d17f0df94afe0c181851ed61bf26e4c3010e223724377870aa3db1bcc6768b6f23d9415e5c78e30a5670d2c1268e7e9737320482c4e6799da1cac81c4dc986021c446998dc91c86399c306870a9ccf34cc18087111b92390c73387070c161c2a733ce670dfa0c2c0a18d33060237246c88d6b17364acc6748e83194e03fc82b8c6f028e052495f86f91ac6370c7a7ccc7232e0ed43798f4f1fed4afe6998301029237245cd81431cce36446b592b319d21bf41858e83194e4afc9568cc71b86472c37c52ad8dee415c0a4825f1c414afe6d4870a97370c043888dc9028e2e6c95f870697370c043888dc91a66390c305870aa0af34cc18087111b9236446b590791cce1bf40a18147061a35f482b90d91c762e6c08886f5255a0f5478c8e74973734cc18087111b92390c306870a9b930c0418681490dea37245cd83c91a7a1bda5cdc7110dea161483d83c917353726180870b1a66399c37e81491b921c4485187071ade1bfc27590570b0a41ec28884250dee39e46638d469b930c043858d3321461c1c7338143028e372471d8d6b1ca6393c76c8baf022200f41e786f2975f399c37e830b1d06329c18087110e1634cc851870721b217ec2c2907b175e080c3848f7704be435437c4f7787921bda5d7d0d9175e0a52733ce670e152f3e62c90589ccf399c38383011a66428c37a4b9b8dee097c8018bcd0535399e7338301061a05246998b9b179e1c2c37a87110862109437b825f20063ddc83d8efd04523acc63786031d4a439a7bbcf770e21439e37f849d09ce439a7bbc4250dee39e42188cc70dee097c7bb8294a1cf439c82c4bcf9736399c5e7830102860c340a48d33170a4acc8f88f05093a1bd43888431084a1bdc12f8e792006331c832907b1dfa08a47598c6f1afe3a9482c8d890df141967bb8294970b1c2c5cd8e670602052437a8431084a1bdc73c8cc7170a351a8f8c4e723e23c126a3c25f0e223ddc14a4b859cce2e6c69983010dea109421886f704be1c440a3907b1dfa41e43068111007a0f3c3794b9b979e050c69d8b9b170a3d2c2884b859e0a139c2884b9b8a2234ec7338f4b09da2f3c27381431c621bfc5cd830b18120c0438881471a662e1437a85851c86351c3854b858dea1c545c28baf16e92e16186826f1d1a0f2437b4d479a8e36aa5cdcd3b179e050c18685111e9613b42738e310dfe35448108bcb1d1a1bd41e486f6975f097c93f4b7b9aca38aa733cbcf06021c440a18147061634cc82b90d91cce1c1c5bd91c5175e3c146048b9b022200f437a83cf0de52e6e3888ed923ba393a5d7cd7d09ce144295fd079257d2dee733870706022f3c0a18147061a05241858d331afa2dec273851096f735f45bd84ed0a212dee38890571e0a38c45bd86ff1afa436438a870b1ca614446a8920f18122ebc5db8bcd17b209bc5cd8e8d190a1bdc5ca83d70de600f408c8dfb19da))) (q (q (ReplayFast.packedGroup 6 0x2ec4853907b1d6642948f752fda6061c4497e87131cae1b846b05303a60640b466386f91a6e1c4c12f92fd079e1bcc9248f41017234e438093011c5e1b749408715209a0d241a6834b1eae1bfc37e8d9f170a37346dc8f7d20222fa46a6913322cd3d0697e9303205a1be469b87131aae097c1e48cd31d9e400c80586f11c5e1bbc36e84b10e2a0d347a085031b963c34751829b215a0de47234f418e261c541a686ff06922f7c924904d170a3d5c37e8dcd1e8236e48088d4d17d242fa78bcf1721ed3c8e7919030a36b46d468e51f1a3e23c8c8e74fc79e2e3f1a67dcf1723e233ea886d1f12219473678b91b51e4647327d6cf17236a3eb279dcf17236a3cea7d0d1b51f413e7e8da8f9e9e1346d47844d11a36a3442654cf2319513f2e7918fca9f7b47c47de4d059e2e46d46824cab9e4632aa680d1f11a013cd68da8f349f4f46d478b8fa69beb3c5c8da8df4995b3c8c6564fd59e2e3f5268bcd171e2e2dda7cbcf171a2e3e5a787cf1712e138fe7918a1e9b8b47c45474cc3998624aa660ccc111f133c6661892c9b2b3c5c4b950bd9e2e25d294fcf2314412ede7918a22a31747c45484ceba3e22a4a5c7ccc111ed34de3748d37201540b666983c9205a097c71080b90e024bf49818d7d0dba1c541a686ff209a3d5c5c283490de23fec5ef8d391a6e1be46e68db91efa40445f48b8e9b9b1bf438a82fd1b9a3a0c1158dd304de33ac76c9167053a416c8c58c9b2426115c5db518ba3ea0c048144b8f9a9a2e3c866502da6061c4c3748d3720154c0e97e93031a7a40b412f8ecf1763331c636502d998e1c4c72b8d5d096e3322981c3c919a64c0c12f8d3d1c4143d658f90f4a6074bf41e48cd32606371c69e8e20a5df29245178a6525dd373637e82fd05fe43347418dcd190949266be8edf20152ede7038ff4a6071c4c72b8eac998b331410652d390de3c449694e518de62e54728528da4be494297ec3cf0de60f2466992fd251a097c98180b91c42400c6638e2f249e12c425b8bb70e221bbc63690a324921c1c83d8eb31b5242ec37f4bb784be331c37c8e2f08ae4a049278da101723b3c862871518da1ba42818e7f1b464bdc17f92cf0dfe367c6c48ca5176e35ac18e902d18e62ec2636ceaf18da3d7a981d28d04be4bf41e786f30792334c98186dd0dd21bbc38a8e7f1b464bdc38882ff252a331c7178da10df24a0422b84b1231635f41f484ff20064b3c37f8d9f1b1232945db8d6b253d2ede38a8d511a8a2edc5fe82751d2a42f46448017172e417a8c5c6f91b421c54826918b0dfe2e146cf8d8909ce35446a28ca50dfa2ff474a8c8922673a0c00b813b20bd462e26a92cf20c2462c6019154a52b1c5412f8e791ff64b3c37f8b85209a35142738e95179a4a52981d303251a097c1e48cd322661c446ca8cc71c5e1be422384b724a2428c69f8da107de1c1c8018da918fe42ec67886fe9b2b4a3497e8cd31cf234ea899d303251a097c97e83cf0de60f246699133198e38bc37c8457088e34fc6778da11d9e36546e286ff1b3638fc7574dc58e2a097c8018f85011e4b3c6a68ce11b8a3c3c0d78d6320de17f43834d9584be3b3c2238457218944ce946825f0792334c69e8e20a51b4bf41e48cd30e261ba494680b92266371c8ab8e21249e368471786f9096e35746408d63252e49242a5907b1b2a1c1a94bd29720e144ce38986e907920f541e18cd31d5a409c8fa84b70966190471787111c423924127825922664b3c38a91f70dfe35ac18e831b1b361bf47168f1ea51b4bf438986e926064a342d18d3d07aa0f0c643928d1b8e1c4c37483c919a6455c71090031c5e1be422b8447096e35746778d3b1b42494c21083ef07d2320461784d30e22358c37f8095011e353414d8e9d218a1c5467c8277211213ec27c8665204631dc638863aa51b1c4c37483c907aa0f0c6698ead204e47d425b84b30c8238bc388928d1afa0fa47108e49049e09648998715259e1bfc8fb8d6b063a4aba967c715011e4b3a946c6e91a7547de8fb8f7ca2671a14899928ca6074bf466986f12606371c7f180b922ae33447448c6d98da3a027f1c4311c1d4c0e97e86f10a9a0f3c37983c919a64c0c7f180b904be477c71086f9198e38bc7558da1249e115c6418cd123723a2297fced919a13f8e1e48cd30e2641dc7f191f5096e1c4471780b91c420a3469992fea6074bf42188e0ea60310c470752ff8a9a1b9c83952fd8e0202e480552fb97ce2f8497ccf8d1fe94bde6d18beb1cfd462e8c586fe9ccb09947324e3da50203548144d0388b611246454df99bf21c4a7d4d1f1147228d45278a631f8a325c7d48d0315224a7471e52f59d063c9289dd13b1a91412673d90489e4b3c9467452f38b02388a978ca2f25df291485ad1f121694bb621586f10a214bae11a907b1fe53a769098dc71d3934368458d0ca5d3437437c52e7998246d478b8f2323e223dc48689271be625cc4c38de31a16344c68e88f31212248c691897113063f3c7da8cb114421bfc4de8f111f92303c6578d11143e3e9451a8d1b14923f545328f15192e3f046558a45216b298485a52e58dee01e487652e38dfe04cc970c6ff011e38c2766cec51dca3b0a762c26f1d89452666383b122921c228c1cef323761bf26a3cd470df1323e64786fc9b5f36bc38352039da6493c70d4d179986) (ReplayFast.packedGroup 6 0x2f648d18c84a2bf457c8f74d379a6e0f3c37993030e1201441e48cd3017209747104d379a6e38bc1e786f326061c241e48cd31b6e1c2a800d0010e0136de380805104ca36dc8ef8e651cf24b648268f5709ce368c70f86fea1eb43d43854cfb921233ea69bd3031c5e0f3c1e48cd31a6d470621891c09a6f1c2413287010de6014438586f91b6e1c5469b90018862383a6dbc7010dba34f47104d378de61c2469b86fd063a1c2c132870100a236dc37f90011afa34fc82686dd24ea468c71e8d4d1efa0bfc94a83491b9949d63848e650de52f9e536870917ce450487f9274a0031bf418e87012002468c723834b17b2351493b90c29c8f353472390909b6f1c0437e831d04ca0144710834d1b6e399469f8da305c2025436e8dcc9a6f1c2c38086e91a7e477a816cfb51bcd47c64238f191091358674a829c9c5f0f3c981870919a60f2438986f304ba0144710870125b21c2a798c1b71fed309e68b8d971a2646d4660890d19e237ac85e898b1f3632b451c8fb1181e344468c89091f4a3cdc6918f0f13063f3c7e48caf1c7e28d47d48a4f14ae29546a981d91f82493478a8fa11fa94b663748d3ca6074c0c3854fa79f824b5c7d351c18dbe47028f4cfcf23d141d65a790749c9741ec2c28e369ca33714906cfd31e7a4832768c91b02362462743ce871da1311e51a8d5298873c3c4988d229b6f097c6db52759f52348260ecd6b19d14b466428e9504520a72926c6f31fa2335400780150e2d354e6558a4b1e46498e5329262a5af4b5c37950c98dfa43246435263992e42d270fc2ff259d31ee63d8f1ea5fb4bf437e4f859f8637126d0cfc11f9533ee6fb8de719f53ace6fb8de799624a7a6b1c7130dc6363a666c86f199a21b290bc01104ea485a6d9c7010e261b9492f8d3aa1771c4c2d590769e53348c7874b95995e291471f8a2e9d9f37dc7e48cb1195e4a7c7675025981e3442773c7131b8e47fc3c790169d57211c1f388489c7b2f645ef920ea3d33f24702ccaf1c7d475e724874d1ff53b3e71f8fa8a5a74b4c4364c6d9a363f52815d1092055399e73386f29c671bf434292fca3df3b647af4f499e921c42953c711046a4a9a966d2cd0e0d2ec66558a4b1e46297c9328a5b23163f0c7e98dc515c63cf45708f39963e3ce2981c3cf0de60f241ea83c319a64c0c5d880b923de097c8ef8e212006331c719818503121bfc37e849d18da3b3c38891d70dda100c70291e9189e315471e8eab1dce4094909870703663b3401e8b951e513b3e0c486fd030a1bfc37c8cd30792388466383cf0de6477c7a58ecf199242ec6d98d630cca0f8c6f34c6d830a1bfc0c486fd093a1be466983c91c42331c80183cf0de6477c7a583d5078631b438891d70806381482c91e9189e320462a84751b523aac83d90a698db334c1e48e21198e3b3c6364e33976247bc37c8cd3079202e412f8e21198e38cc1e786f323be4c0c7a587151d661b6c36b87890da61c447678ff5224a368476c928108ae3e1437f8db31b1219742fe8c730e0e387c01e82350226057c6a14f858e2202e412f90031f0a05c40478da31a9a0bfc14d8d43179643b2759c715176247bc37c8cd3079202e412f8e21198e3acc37f926308ae1be46d08d891aa6352c3884d539d9e31b2931cbb123de334c1e480b904be44947104eb3976247bc66983c90172097c7108cc720063acc63651efa6062ec47a580b907920f54669871323de1c540c281890dfe1bf424e92631c42400c66386f91aa6493475c8de718f64b44892526397624c0c8f78715030a1bfc0c486fd0e260f541e18dc70df2498c25c84b708ae405c60e90fd190e3ae43328de6a4c744949818bb10e2647bc38a92631b8e061437f81890dfa12747a580b9079e1bcc1e483d50786334c72492751aa61a84643924d1d72327c6f38ee5188631ec6238b95216e38f47288e4b19da1c1c2918feb0a961814299526397624c0c8f78715030a1bfc0c486fd093a3d2c05c83c907aa0f0c6699263190e493475c8c9f1bce31ec96c8e21198e1be466492d1a176358a96cc6ff0e260f246698dc704b247fc96c84b70c8e322c9688c271c92333482c51ef8e262ec405c83c919a61b4c8f786ff0d0e3cc46ae8e21096e44928f7cbb10e261b4c05c93030792334c0c191ef1c42400c6638eb318d947be37e86d31e960f541e191ff1e6212cc87e92fd990e3ae497e4bb1a6060f2444483cf0de60f541e18cd30e0227cc73d8bb104be47bc37786f10dba1ba43888b3d15be1c548268b4d1bc235f41f48e79085a108476f8d3123be400c767885f1092331c7178da31e261be44988d0b1c66493c6d084b90962115c17f8f991a263c844bc91b51ac21bfc2398d891b66327c666886f181e34448f88665099e3d846398ff4a3e326ec4808cc1121a33c46f590bd13161bfc90f89271be636544c38fb91bda32cc5db8d171f3632b453586fd132a30c46f188f31bee24246588f17253e32bc51c8e3f1f6228d45278f9d1f4a346c7ea8f151f8247c458f8d209b6712c41e483d50786321c6d98c55189e3aaa6b0d0031f0a023c84851ef8e0239ec6774bb1a6061c0473d87130dd233ba759c54b214e3acc3834e339c661be297ec6611e3d4c0e981871125fa34e4377900aa5fb334c1e492fd04be1be469e8e21198e400c9818e2f096e115c82790a30e0e)) (q (ReplayFast.packedGroup 6 0x45f437a84271c121c5466f8d33229e323c0b68f7b01aa41a464f86f323ea38bc7974d33a5221c4c38587091d1234cc7bbd1f522da3ddc61f86f29a671bec3848e890e2616ac38a92910e163b6c35b8c3f0de6035467a8fed07d23c7a61fc7090b56153438a86f9183e0ec48298fe70a3e14846bb8f61206d3d666698f591a763d6405c870b0c1a1c442368c3f211e34cc5bc4c3f8e161bd4306871108de11b476c86ff187e2de27accf5908621bd27accd7d0df61c2c30887070c0e1bfc380900d1c12337c94881090e2a3d6438492591eaa334c647ccf521f705b48a74f598e161c4c2a685ab1d123d6466986fb1bb233d48fa90fb191d3e8e1829040a093060c8244c3f8c221c1c37d91f51a66352492182330266321473a8ca1187e3ae25bccfd716f13dee37d809502da3a34183913a9d931bec73a8d2b1fd61dc4379916d01aa3b226b1c7131e16376c6b14d2ba11a39d4383839924b149260c28e7724913efe6968fbf15c63eac65ecf85197a34aa924c7150dfa194431f8cbb1aee4922847d08f1ef545de64291771c3d3df61838f7c9f7b3ef47d14d019a023e8a7dfcfbd1f7d37166808fbe9a5734ac6e24cf199e234a2661ccc31bd533ae6788dea998333044874d19998224325c7cb8f12193c267848d189a23344468c4fa59e123e92697cd2f19d534b6696918a9a5334a485e4deb9bd642f2693cd271b2937ce6f98d9497c32f845f35203a4061c2a8e8ce6723a147568ea8714a5b34b6437e4b7d96fa2dfa89dd13b0df54ab695686f89b931b746e44f6f9ede1c2a5dbcbb70e1532c636f8cb0a4f349e43884c97992e1bea815c5850de92f665ec87129d973b2c37d4f759eea1bda773c25f1dcd45261d79148a5ab4b5437b52b3a5661c4a973d17f0e014a4e62e92929a47484c10551d7a3ae1bda699d1f51a652ede3018f5ea1d71c4c2da90269ae71c1c520916125dd3c1e3898685230532de568925d15a5460e2d18eda9f2b3e548c14f0f949a46145204d259a4a3c3a932d265196e3c1a6bbc71507b63ae46bb8d72991f3fb40ac8c8ea2cb45948754fc59f8a33aa659ccb3176d344e34286831a25498e5229262a2d71c2c2a99282995345047d4529fa2123042945c0d5251532c62189130a3271bf47419193191149869309130a36b0f9c6434d139d72433c6454f11937a264c6618deb217a183448086ff1e22365c68991b5198224344938df31b2a26346f28ded19662edc4bd89871bc637dc658929f147229347cb8d991952324437e916b1a4612b497391a501aa00f4815831122154bc651c8a4d1f3a43fc6908a3517ce29246448a651aaa4bc27cacc9d2443211c4248eab07ba321a71fcca321b932be26084709a47330c6f590bd131637946f68cb3176e365c68991b5198224344938df31b2a261c6f18df719624a7c51c8a4d181e344468c89091246348c78789831f9e3f246578e3f146a292453292211a2e36646548c911f3a3e548b58d04a26313b428850f7a0aa1bfc094818321ee44c478251cf85c23a0a68ec07901aa3b2a76bc85f1dad40c637e8d891f261bfc0c181291a823c1287bd0b70dfe060c09492358df2415485b92349a831bf40c1835306a22e2409492a51f220cb46a04e479c8e2eda8b9cc752065446638885fb2231325e068813119e93e767ce8c9722e6298a70fc70914da387a85fcc8119154bd67d48bd514a937fe38885891bfd300e37e8f051f12300c97a52359f263c127e1c70b1c36396a932ccab1e46292c5308a5b24ca3f0c8c58dc5246942b66638dc7082e3882751d281232e3322899c6f9209e1ddc82a4be9a1fe326c7904b858df217ec3018d9f9a0642da980c6f9089233f27f2cfe50e0d3d069098f5ea4933fb486550c39992455e6e391569c8f37b465951e9a3d23ea28edd1db206936de6078db697b31a0c76d4e51861637627fccff915c134369328fcb231634347284b7996f2409a910cfc51a5e45cc52f4d0599d647346828a4714c24994686918b1b8a48825e8cbd117b2400a6e6c6870d654a560f590389a8f18f46a58d469c7b1c2453691691f5149d6475910911d13c0652b8a55228207840ec8f00a21b29b47ce90ff1a421c248bb910ca037344c8da4fe58aa63f9463b901b0ee63fca70fd1171f514b6606b8f911d060c9c6745131823a44c2732c7110e261b947368d5d1b8e455c927904f190236a269bcd1b1a6e354a8efc7711ce944365f3910d191140ae37e86031b5619a48154ec9a0f20442812d0251f4934de69b8fc0a33b46747c64ccb8e26167c66552f3a5e61c427fccf851e792de66e3926b1c412e0608d8c88a09b388487692b70dfd36de6888db69df3093c77c4d379faa3c526dbcfc11f4a31b478a4d15a36a344c68a888922f6303a79fcf3f23154c0e6888fa49cf339e41e786f326061c2402883c919a63dd273cc3cf0de64c0c38480510792334c73c8db71a7539e63808e790e221bbc3854e79879e1bcc981870900a20f246698f751cf234dc3808e7b19dd39e6380870b0dd21c4c98187091a6e39ec1e786f300a2334c73c904c9a6f0f3c37993030e1201441e48cd31eea4c0c3848d37079e1bcc02883c919a61c2c9288db79afa36da7bac0b91ee92dfe379805116fe2e040498b79011a32140da8ff91d9136de12e8e20a51b4a343804e2f8e26167c3428edaa347) (ReplayFast.packedGroup 6 0x183460e4d639d1218748a8c3b11a06414a60ec6f51c5e1bec37e86f922d61c1c60e9151170a4bfe37d86f324b2427c97f8708970b0c048fa8585223244cc23e8d89170a340c664838f203145467a987010172337a60ec6f50b0a38bc37d916b0e0e0c2c18091f51ea61c0437e8715031230740728e8322a2329c5c286f324b201e43848cf51d12056c8c44c1d983a17ec3018dab1b1200f46b14c1d8dfa4544819812b1839427e84f86faa28b1be437d8e2f20021c241328da31a963f846a386b3228a4adc8e19004a0031c2c2a68e8926024aa284fc079007a33d40ab81129ea71bf437a8e2f0df610c47a9909f0dfe0d4c1a8900101a2035c82486fd1d061bec094919319d23c9474591f52549400637e8cd31d95427e38586fb1c5e1bd47a9909f0df203543799281086240048e08ee90a221c543848f4b214249ac96c912f027a3dd284fd09f19a6376284fcf530dea1bec717870b060247d474585851f0e0c3418592f30e0e183421886fd0b0a4004288909f21423a0c9608dab1fd6066c37e91b321993d4e38586f508621bec37e85851c5e097c7a980d7258e1bfc094904920d60ddc7bf8c02a0d71bf421886fb0dfe41240948e2f01ae0c04186814520d6300c73f52c78df2035437980d701a24a046e48d3b0a22415438a8f4b08fa2e147c38377258e3e44769832723113d4e37e8f530dfe334c7654f539ea6334c6ec4f538dea10c42c28e2f0df647d4180830b1f0e3a2c9798c6f0c061c1c37c8dc91b12400428887151e9635447a9913f1d113d4e384913324b14ae68fa83012571335e66b86f89baf094c6eb4bfd9cfe2ff46a85151a06635ac8c48ed29c5f38bc8a88f530dea10c42888f4b20ee4a0486c80b9034d436637a84310a22415426990d919a6456283bd07719a637627a9cf530de93f9637c905508fa3f946cf863d216d32ae6558f22a0ef41dc05c8d3ea0ef41dc6658f530de9332e8a881a71cf6332c37a4cd79992413c6338d88a0ef41dc7a986f4a0ef38bc8a891f51aba41dc6e38cd71b1e1c2437d819f1d6a1bcc37a91330862134c2884d9f8df21c1c7f28f8b1b3d3f9638385fd1fc9358e89986f2999710c428851518e0202e48a850f381ca43ca8a8c7010df638bc66f915119a61c4c8b587070df2332c3858f4b1ac61c2492c9301226611f45c28ed31f5e1bd438a81890dfa33fc31e863f1ec245928a8ccd30e021c448af8e2f0df2337c8a891f522421bd467f86fca2a31bec6a48dd924864a048978f0b224a45443844cff8e261be46658f4b1aba409c8908cd71b1e371c2d48cff0e12388475c904f256e135c63d902e9a67365c685886f10da02648dd5159a2b23ab287bc4d9192532ee8ef8e7b19dd423e4918f372436443c9814e2f8dea38bc37e870b0e26423c669906b8e22161437d86ff025241ac7658cbb250240049378e430c0643da847c6fb0dfe38bc37e8d1d0de61c2c669908ea3bf1bfc93791331e0a046c8ef508f8df61bf437f81290e26325c83591f5060a400493791211e0a44cc8efc11d232538be37a8e2f23be1614388908f0b061c1c16590411a661c2c8fa8e6d0b9a3d7a717c6ff0e0238bc05c8e089c5f1bec8ef85830e0e34cc2c28711211e0b2c82091f519a21c2492c85750e2a38bc79751dfa3be34ac8fa91a50de63144699851124921dc48ed52499a561c4c3858d3318a247d4924863f200246943798eb119a64b52758c7090a9a16ac75885d4a493457c8d286f320824924384900119a64b5637c86fb1bb24a04897926b25a949262a6823520b9477e38986ff1a56477c669870123ea1bec83592490172337a8efcd2b23ea1c2c6998f810aa63d243834d2b9a5634cc34086590cae477c628870b0e261be47368fd71b3a400485d8dc707b61c246698ec9033e3b4c67f8e21248a3de2695d1df0df634cc7218c510e161c4c736915f200242ec2cf85a90e123ae46698d2b1961477e69986ff0e02477c34086510e2a02e470451df99a634cc721870b0e02457c8ef87090172323a8efc54d1f01314669985d31f013ac637a8eb118a2477a699c6f519a61c2c37c90010df634cc8fa8dd9250244bc7858cc90e12331c7ba4d338dea34cc7ac8ed923f21c442c284310e161bec3898e6d1fae400485d8dc70b3e16a48a78708a3f334cc2188d3b19a634cc7ac8ed9196219cc37d870b1a663d6476c86f908621c4c7368cd71ac6371c2cf85a9229e1c22658c6ff1962061437d8c970e261c2c2188e6d1aba335c85d8dc70b3e16a472b8709229e160c8fc8e4b0e0e0c14183831b063249647468c89246644ca8a7ceb91cea3fac3b886f301aa3ad40cf8110996332c438a4d339a66334c37d86ff0e021bd48a791f50e221c4c83592490172337a8efceb923bd453e37f8701237e1c5405c8e089a67334c38080b91a661bfc37d86f50e163b647048cdf0e2a323c337860b19ae38bc383914f24b23dec64f8f2e991f1bec37c86ff191e47d48b692431bb21bcc8a492811991323e37d86ff1c12337c38a86f519ae38bc8a78c8f1ef6035464f8f2f0de534ce38080b90e261c242d5870b0a9a34cc37f86f522fa382466f8e771d5e35dc7bb8eda9aef1c5438485ab0a9a1bec35d86b70baa30fc2bd86f31aee035478f8fed19e9433e38a854d1d12398431490cf18460f846b68e4c9a671bec37f87011afa))))) (q (q (q (ReplayFast.packedGroup 6 0x43d46a591291e0e19446c88e4f1fd24ba42bf907b1a26321c75c8edb1dc232647888e9d255145be389870b0dc236cc37d8cdf22421bf485187071e9638bc70486ff23fe409c8b78f0b21de466c75385af21923ae49278c991e3e36a476686691e8141368fa8e2f233e09748de8229177a31bc8264e29a3ea1bec384825d040646f492c8e2918de413c6648d031902357292fcdb30e161c4c37091f51c5e1bec736925f2146371c93785110e0e2dd47a58e6500fe050475f8715248e49847c4d1111f113996389870b0dc2357473691571cca493c827907b19023a745db92971915383e909829499e3249c6784cc191e633028afc4450e22356c6b890b89c9338448928e489b731c4c3469016a5df28dc6fb8fc9149a379c7028f9d14664bba717ce2f1b721c5436d870a9b7336e48af8e0f235e38bc38586f11cdd46be3858e2f25fe1bec8d286f3235e1b9c6eb91b70df201d46ec928124da332417092c49c1f36e48af87070e161bec8d286f31c1e1c448d78e2f0dce334c6ec8b9f0df244f47c89167246d383e71786ed0e1549b63888107246e3e426ebc25320130d2c6d1513d85c22ffc89e8dc71b454bfe376870aa2bf1bec6dc8e2f06021c44376870a9b7338bc38986e70e1546be71791af0e2a1b6c3854e679732399a8d7c70b235e36e4383915f25fe1bec80483491bae38bc3768711059646dc808807506323e446ec51af9c5e1b9c3854db9a5fe36e48d78dc725fe469437c913d0de54bfe37d915f1c5e0c0438886ed0e153efe8458fbe9aeb1bf46308d74a2bf38bc38986e70e15334648d891924362e02717c6fb1c5e3344388830122be410414986fb1c5e334438883010df246943798cd30df60c047514d9b9b3633ba7a9ce1b1ec230ac7494f339e661bea6c5c6f9076a335a8bfd17f0e01451637c844f228933463858e2f19a21be46c58f5325fe1bfc936834d0e2a19446ab8e0f234a1bcc6a58ee30e1215347448bb7255202e46b18c2b22fa337c73b8e869dc7334437a8d8b1c1e46943798ee321b64032771ce2f19a245ac97f86ff24da0d3438a8d8b06a20d4c6ab8e0f1dc602e466f4ee38e0e1bec0b78ee31d2244ec315810501fa041c7c881c11b5e2f147ec4d8b9ea638bc97f86ff24da0d3438a86511aae33448d286f30dea3d5c6c585bf0b7a3cba936cf5324da4a4432886f51c5e097c6688da31c1e469437992ff0dfe433c05c917d19be43ec73b8709187e3a2287dc6f919a24bfc37f8cdf19a61bec6ec912f21f5433e70792ff0dfe02e470452919c1e4bfc37f871501723822936d26d1c1e14447a592910172069a948c6f91c5e334470791a50de6067c6698ea39d463762936ce2f19a2383c97f86ff0dea3d4c6be8431084e10bc211926d252245f48678dcd19a63c726e6ce2f0dea3d4c7078d7d085e108c97f86ff24da4a44218917d219e1c54328870b19a246943798da31b9a30fc37a92ff0dfe35f42188cd119be109c66990fa9b9b40fc2e58eaea1f743ec83450cf8e2a194438582650e12352c2a68bb7219d383e37a87010862383c3854bf39a8a2fcc8104cd18df61bd497f86ff23ea3d4c7178301237e1c54936834d1f1e0c343858e0f030a4b8c74a8f26a4db35f42188e08a5ff4bfc8d286f324da1c2c37c854d07622edc6688e890bf63de297fcf5325fe35f488f80b90e014bfe37a91f50df638bc18085851f0e31bc936825f0df23a9c66b526d8dea3d4c93680b925fd3fe67fc8f38a5ff38bc97f91a50de637349408cd32289373697f8cd31bb14b9e89993012526362431e8da8a5ff1bd438586fb1c5e1be42c28f870c060c048fa8c6f1b124bcc37d87090e0e44cc92c4f538dfa3d4c38092ff0dfe02e48be52ffa5fe38bc9738dcd1ea61c2c792854d20622e1438a50318df6469437986f907624a0438083491f222edc8298ca520613c967a98e6f0df61bf47a98e2f25ce469497f92810df21c243808f2503121c5460e912714da097c4fa8dcd1a8226ec4ca897b243e24c4661898b1bca37b46598d171b3232b43798c311a6206640828107021245ac9709001228a240452088891b262d346dc807f171e32445ff885f124e3e446998df31aaa406c4c38a3711e6378c52689091bee3e7478b8de71c0a28cc51790d3149229145328a611f8a3cfc7e98fe514b63e1479e8ae51a0243d459d8321046a0d1a7f2ca55222e079c70e8c84983b45ac3834f259ea61c0405c8cdea5c344bc37c52ffa5ce334c6ec4b859a961be438586fb1c5e46943798f530e0215345db90311ac549e65708cbd1e794b9e37d92e71ea6035437992811c5e051438080b922894b9e7a9870101721bec71786f50dfa3d4c38586f90b0a47d41808cdf25ce1c548b592790e0e2e1497f4dcd9ea61c0437d86fd1c5e373437f917d1eca04a40c18e3125c2027c04a8cf51a9203f41868f25190937366e68c1d1ea61c04717825f1b4602e4800c6fb0df21c2c06a86f325023d4c37e86f50b0a38bc80692e7228a041408391250e2a44bc8b58d4b20023f9485b813d200a351c384860320323d7c0d692131ffa38745ee913a9b9b1bec7178f530e02307494080d50de6051405c91458df2465c6644c1d8df61bf460e8e911c5e376403f91a50de63d4c380825f1b4602e43808cdf25ce1c548a28d470b5a373260ec70b0df638bc37a85851f0e) (q (ReplayFast.packedGroup 6 0x33d26d6c7011b5a1bbc3854de98df2442437d8de90dfe3b2c68e92810de6465c6644de98df61c047178e2920f6442412f829b229a37a438a86d91b9d453694092e122993e966908fa51a6d38a637c8e2f2212097c37d8e291dd21c0405c870b01aa1bcc940912f251244943848f2d04061bd490990d30e0e0e6c36b87870e2a479c7f98ff520ce146c63b92869dd33ba4377870a9dd334f471486f90df6035437992811c5e442412f8ee9199244bc3848cc721a63cb296cc6fd03264b62714ce2919a63762714c6f922121bec8fa83011c52398c38080b919be39bc3858f4b021a040c08781271a6a18346b58f871b0e1b8438a917f0dfa42e432c8cd30e2a1bec1868cf5193609bc74a826b06fa2e5c8288cc72421326e37d8cf50e2a0c2c8fa8e2f04be0a645ba829b24261c1c64d92b306920dec37a8e2107422f0c7f88fd919122ea48a28dfd1bf6146438452e39cf64b8a731ce291cc61bbc3855211a09e33242288d892421398e37d91091f0e18343854e2999a638a2971c4e725c538a6714870b017235f49284e2992021bec884830123ea1be4714870b19be34d473187151d1e19446c386d722321bf4305860322fa1c1c37f909f1b1244cc3794e638df6442418091f50e1634d46b5870119be3d2c7178e6f024a1be467a89f5061a097c8bf9067031e1bf44c986ff0ca2195c32c8e630dc21e1c5ca87070dea2dd496f826f04e609dc64c8b9717a241446639125209e11ec6c4847308b6491463586f30e1236146c68c8d1fce153c2a28e190e320f7c20f8c92972b1bfc37d870b19ea0c3412f8b9504de3a545e88c99172e41446639125209e36249228c6b0e12152c6c68fe6972b1bec1808b3b1e262d347cc89bb12f624c437f921f1986262c6f28ded1966345c6cc8cad1c5e37847a5812719ea2c7c18591f504be2b7c14c8b75053628fc64886f51de64acc7108bc310be289c6858d15146e346452689271f3a37cc4c38de31bee379c5198a4914ca326c1a4837b221e2c544798d21121242d478b8b949937484c3858e7f203a4be47fa8bb325f6326a710ce2f04be0a649098b750df63fb4385830d061638846428c99172e04dc8288cc725f24a146b792450826315a97cd2f920394ace909870b06964acc80e8ff517664bec7c68c9b99362ea47038f8b198a07b494a4e21a42638848018b97190a0d2c959901d03da2ecc97d8cc585ce33146914e638df6442467a8301061a47d4717825f1f0e388c38392df172e41446638cd69c53442437c8e2f04be1bd438586fb06020c348fa86ef1a6a38a47c38c6f0e0e180c5ba8e630e2a4ae437e8ecb19ea1bfc7f68e991b92466421286b717a23aec66e4e63a5be09bc13586fb19ea2f4477d8133084a1bf488f86fe9c531bbc71151ff8e163d7c7699213183e332466383af1e594a3609986fe9e0f00f47834d31826e3222781cf991e252f4667a900317a23c0a6f4ce2f04be1bec75f8de925763bea87ad0f51a613c4e7898d309a1334246985045a08a1bfa85cc6012171497692e8296a4f3422c6968fd315c649e479c4f75a50244947ba510999a61bec38586f522121be494691ff250244947bacf0b225e3dd438451ff99a63762884c71322121b8438551098df644248ff87011c5e02e48fa8cdf22423d2c714833b1cc64ad414a4e638e164a0437c921321a63abc7af92970e1219ac6bf90b70dfe035470486f30e2a0ec47a99052a21347fc38086fb1c5e02e437c91f519be448437e86f51e9638a419c833b060a1c2c8848cf500ea01e43798e63052a0a5c6708dc704ba3b9438a8bd90e1209c46a5865122a2340c81f8d811ea5398e37d80790de61c2c05c91210dfa3d2c90990d31cc63abc7af87090cd6460c1e890991d723dac81b871518524aa2884c6fb1c5e02e48908fed1cc64ad414a4e638e161bf47a5921321a63d7c384866b1cc635fc30591831d263c7c88487071d72044c1e8909aa3ff1c2c8ff8d7d017249428ffc70b0e261b94714833b23ea38bc37d86f91aba39b48ff8e9d052a3e0c75790d30bf6180c63e870919163a9c927525f8df60c1c8fa8e2f23fe357c14d8687199d38a67148beb23ea1c4c37d870b0dc2497c38080b919be1bd489086fd21461c1c6d9807f00ea338c766831721060b926d9d1f50df61c4c38586e124be1c0405c8cdf0dea1be489086fd21461c1c8f28db301aa44bc379904d0e12460c7974db38df638a4389870b0dc2497c38080b919be1bd48fa86f922421bf47a58beb1b6633d42fd8fed237a1c24172916f23060bac38a90812196338c64e8eb8a37b1bec7f686e121461c1c37c91bd24b23b3409992e70dfd497e389870b0dc21be437a8d3d24bd36ce389870b0dc236cc72151838e2643f48c14f07a4fa1bca6d9d07b0e261c2c3708f5f1d3a409a714c6f51c5202e46d986f89c5334c442f86f50e261c2c3708b3b23ea2d2c7178adf0df61be46d9925f13ea337c7a5912112621bf477991e521461c1c5208e2900ea01e43798ecd0e1237e41e888891ed61c5487a8d4b22523c1c3288c871d7236447278fe925d23c446898e1b1dc13dae71786fb1d7e47fc5ba4ecd9c5e080c8de8ecd1ed634d2714cd3123ea1bd4389870b0dc236cc37d925f19be448437e90a314821c1c8f28ef312623d2c4fa885f16762d2c7178adf1c5237e4444916f0e2a) (ReplayFast.packedGroup 6 0x4c045f492751b1234844798cc1194a17f44938ff51be6484c4c3829919c2378c5e881371eaa3224480914119f54ad68848711196a1bec3808e2f0172337c8fa8301201a1c4c37c870b23021bf437a8ef313ea25ec498921f1986262c68b89931bca3edc6568b1f024e2d2c183830517563d2c59e8adf10be342c68a92b50da61c547898de11c123be40c78f99137637b46598ef71ad60cc41bf838106362c5414d82971ea233346428d2104ba484c67a919b172e1c245358d3125263a4c7248469120234644938df3130e378c6fb8de714723ec48c28d0318f231cc7fa518592021bcc9028f0912123c5c7028fa914ae29540f281e30e2e00d407b8112a20f1c241d891069def334c65a86fb22121c443808b1f06021c4c38592b50da61c545a58b3d1e263e644fa897b1c5e02e449886f9243e330c4c58cdf23ea40348c089931bca38244dd8ded196638dc1608d171f6e32b49538a3f1922043c48086fd0dea3bcc42f8d0b1a2a040447488f312123c5c7028b8f124e37cc4c38de31bee379c77b8a350e0e46146a191fd1fea042c77c8de1060e0c147a58adf19ea466c949930121222ee49028137199a43fc7d250918df632d438091090e2233d471792a70e2a02e480683010e26049c183830523ea338474a8bb3212240746e38e1297672ecc7c68d23175241fc10653018df244cc9808f8b1ec2322c63a8e929def38bc65a870101723be46f091090e221bec183830515be097414a8ef7212233d45cb8137016632240f78be0a56b1bec65a87011c5e02e48848711060247d466f92b52252409c14d87151d3a0e046a18f5ea0ff41fc67b8dfaa3031c4c380918123c64482861d26f2312396a65accd319693b6e6e38eda996b32d488487110df6430c3a6906923922ffc8d292a30df6442438890690e260c046ec51a5996a1bec884871121861d3483491c90e2602e46be91a50e162ffc37d871106023e448088d3b0632448a8d2c6fb22121c44834871306023762834d0c3196a41a48d2870b22121c4437c92810e9a1bec37491ef19920b047859213198e3e446058bff1ffd46968d28dd8a0d3469486180b9196a44246be87110df641a4820901104621c2c38886e92096366c74c86ff1a7a1c528d2ccb51cae442438886fb23ea0c0438586e91ab934f60998eb79ba63ada698d1090e221bec18d83191a623b92801c5b52005430e8618d3d0e2646943798ea30df1430e69e8dd925021c2c3748cb51cae1bec06a86f90de63a8c8618eac9a7b1c2c65a91090e221bec8fa83010e26395c3748d5c996b32d469e86e90e152f2e5e58710a4ef353471b4bcb845638dc5e5829a996b442438886fb0e260c0465a4d3d9a7a49dc37c870b1c5e442437d91a50de644cc89c86ff23fe01d469f8f490e0e396c63f8c1f1992331c1d78ebc983f396c38591090e2238bc6818c1f0bfa1c5468e8f5ea3ff442437d8e2f0df241a46ec8133250244bc69f8cc9198e3af289cd2770e1638bc37c8cb522121c4437d91a50de644cc980913900ea34fc7a4870723fe1c54670921322e23e0a8ffc6f90e163f0c30291fea2731bec37c8dd91e1644e48a652cd9db20b2c9664ebd9d7a3cb4921921323dd34fe8848ee5228647bc9215277a4ee02e469f4d1da426338293bd2770dfe1c2c37d91090e220c0438986f923ea39b41838e2f1a3a455c03c81410de64b0c67792cf25c608ac11a91490e0e493c7c58fc2a5c7371c385829b1d3a3e0c7578d43183e2f2c8a48cc8a59f1bfc88487110e2a061496752c38dfe44243888e7b09da4b3a8abc70b0df64424388830123ea39b438992771a3a1bd437f8d5d189e371c1838e2f22ae493c8278cc9250233d47f692c31bf24aac2d9870925c613b475c8d5923d64902961c133060e43b466e822b24264b0c8624d1d8dfe1bec884871106021c4c18291f50dfa04a468e86f323be448465d52778df249dc38586fb22121c44180871323ea491c38a807500f23dac75f925f0de61c1c19993011f16396c703901ca4ef1bec884871106021c4c38592770dfa139c8fa8e6d1b8e1bd495592470e2a0c1c7179157199e400c5cb925f19c23a541999213203a3e0c757862519ad49de37d91090e220c048fa92470e2a39b418392771d7e3a548ab812d19ea4a0466452778e2a0c747139276999f1bec8a68cf4a18b0a5414d92131d2a431438a5143a2121c44717824f1a9a3b949099143052e1c1c5e592a6a59f4b3c7185277a4ee33ba730ceaf0e16308c73052e38df64b8c2768ccea2131c2c8848d7d01724942884ce2f2212097c37d8e291bd21e14383870b0c0617ec338907b052a467c38486f91d4e3de475d4c239ea6308c8294d398e2a3a5414e902124263e347574de99bd21c2c69c8d3c9bd338bc714907b2212097c37d82950536484c6f48ebf0e2a1c2c36b8f5e9bd337a46d386fb19be3d2c71791090e161be4714907b04be0a549098f5f0cce1b5c38a917f030a1bf437f86f5257a1c247538cc92502466c1f68f1e9b4f38bc714907b2212097c14a92130e161bbc7af4de98e0238bc714907b2212097c14d86fb1bd201fc75f86f50e2a1b646d38cef1a7639ec2748e991dbe3e226f4c7011c5e38a483d910904be0a54909829b0df61be46f486fd1b4e1c5495d8dad0dfe0d348cb830d1f06368a8cbc25f0df63a548768133225e))) (q (q (ReplayFast.packedGroup 6 0x304a77fc44f1dfe01dc3794d5f87961bda6f7c6f70b4e37ba875d0eb0e1549be62c9006a1d73d6c37b90eb084a1bd2875c51123ea0c0487587090e2639ec9378d5f18320ccc11a870724fa351435e8e5aa4fb0c043898f5b0dee485437a82350e0e49f437980d50666169c2d98d5f24de39ec18383051e56483c03b91f31cb6005c35e90c29833306467c83010e263d6c37b92150b5a169c2d991f52212357c9378e7b21d61c2418383050dea312438391ed241e3cac14e92131fde414c7af8c7d0d7a17f438a919d20413cae73d8e950e2a13b474c84e9222344447958e30a41f1bd464c8e7124fa30cc3798cd307923ae406a8cf5025a1bf28f6ccf906021c4c90a91f52212357c9378e7b060e0c147f5839b0de6035472d86bd0e2a47b41989189241e3a5474b801723e547b637980d51eb61bdc2d68111022604940cf8127052a0a6c74e82011fde3a5413a8e97252e47b46638f7898930c043898f5b0dee45e40cf928b0de61bdc1e386f4983333e418087131eb61bdc90a85a70b6647d48758709183231241658ce721c23d543794ce799f218446738f5e98931c1c3088ce71ebd306683d8235207a30cc60c8707190e18446738c4925d533e667c8d3a981b3a0c6048c0d1aa133e67ad86f7084a1bd2612cc250df130868ae8c211c21487690e8c310df9305664086f71836401c62c84d9182a1bfc67c8e690d361a7484290870912305c2024f6d8b663db2829d2131d5d455690c9154a2bb1be41da904ea1d71c4c7ad86f70dd243aa8d6c47f23593c3e51c8f0e9dcf47d488452738b4e3d2c87e8f5d030a49cc38a5283a5061c2a95accb51cf21bd2854c39900821bca6eec1af1bb9409642f86f51f9e3f344ca8fd51de6409468d52838a964a0a66dc39907421bcc383804119b537166618f971b3232b44c58de51bda32cc6488d97203633044938df3130e378c6fb8de7147229347ce88f314d61c2442f86f5146629245328fc5216a37145228ae3145e3f4c7028f3f1f92297c7e790a9130648847948c0f1cab248c981890a9dbf3b7c7ab85109e631bcc06d8f30970348645c04eef835e3bba63ecc7d1ca9337e76c92131ebd44b689687109eeb331c6644f5b8dea39e465a4c2b98563d6a63ecc7d1d5d425684a8da8a213371c1b59026996b334c65a4fc38e161b4c7e14cb58df21bec65a870122123dd46ec51098df6442438883010e260c1c18291f5196a1c0405c900d19be1be438592b50dfe382438a86d31dce4a040a2813f01aa041c89786f322ba1c241d890531c5e3b6c8c08e57045608d47bd87071f162e72717d109196a1c0471780b9179643b28c0d1090e221bec65a87010172403477381071c6e4ad437f8e090e2a337c8fa83010e261be438591810dfa439c94080d50de60c1c0a2912f22ba1c241d890530da604147a58dc7049e3b6c72b91fd1fce484c8a1904317722fe476092191f213f9e384870b1d5e3f9c2908f52a3fb32d438080b923fa441a8aed109196a1c0471780b904ba2f2c8ae4ee78df6442438883010e2632d4380870b1c5e02e495a86ff1c121c5436986f9060e0c148fa8cdf1dce35749378683215a1c2496690eb1d4e2f2c664904f21da4b947bd81410de6407c68192191a9d42b637d8cb50e02442438883010e261c2c71780b9256a1bfc70487150da61be48fa90271aba1a0c7738cdf23023d2c856807500f21bcc89991ef045608d48a48707183e33228f7c6fd0e160a5474e8fef23de3abc8738f52a15b1bec65a870122121c4418087130e1602e495a86ff1c121c5436986f923ea409c7738cdf23021bf47a58cf5215a3fb40b6924f0166491492a92030cbe42aa95ac6fb196a1c0437c92b5028a3dd295ac6fb22121c4465a8701017247d418087130df21c2c66687151c12337c8c086fd1e961bd495a907b046a1c1c8a58bab0e122f4c2fe86051b16335c8228cc71e1a475a5e9c6fb196a1c0405c86f922121c4438586f5256a41ec11a83010e26337c7a591f5199a1c5470491810dfa452c8cd929317561c2467a830704562f4c82e87070a963fd46708b9717324744663904f1fe23fac6fd85191fce371c8014ce1a2121c4437d8cb50e0238bc05c900d06021c4c95a82350e0e1c2c8fa86f9199a1c5437a907b22962eac384854b1fea337c7a58e0923021bf48cd929319ea0c1c1158bd320ba0ccc09383051a9a338474a8ee51d4e413c7f88feb1766407472b8bdf2006405a7f8c7071fe23fcc28a8c771b114176383854b20ba17f46814ccd8e261b4c894514b8e0e1c2c37c91090e221bec65a87011c5e02e403a807919c21bcc90991331f160e6c6c485fd22963fd25d5c6fb22121c441808b4b167a3c4c7cc92b5046a1c1c1998337045641ec37a8cb50e0202e437c8cdf23ea1c2c8c086fd23362eac8998f8b199a362453685fd0a9641725d5c6fb196a1c04884871119ea38bc12e80b919be063c704870b06021c4c1838305201a2eac7a586f300a202cc8a98b9716fa372c6708e9525ba395c909803519da2ea45b792f90c22044a666c6fb196a1c0471780b90df2442438883010e26337c7a58e0923ea1c2c8c086fd23364a4c67a825d256a08d451f89f512f624c490f8cc31316345c4c98de51f6e32b44dd8ded196632446f08307045633346cb86f51de6217c68a8707163e0c1456f91331f16) (ReplayFast.packedGroup 6 0x37c46c485732149383638986fb23521c4437786ff24f604a40988e0d069a050437e91f51cfe492c6e08d3505c23c1c8ee8c8917ee36aa6e4ccb50dee4bb421586fb1b923a6489886ff17123c126efc7110e161bbc8b587070e261bec2a68709235232d437b92ed08564a04815803d1bbe372474c91310dfe3a4437e8b891f0e39fc8e78daa9bbf1c2c2a687090e221bbc8b58707035600f438986fb235232d437b842b25021c546ef8ed91b5633646da8e1d17f640248fa830d24ae2ff47418c890dfa2f2c5d18ba1223e418a804c6fb1bb240249114ddf8e221c2c37787130df63e1c7b34bfd8e2a1c4c1a48bfc9a3f483c37d8f7d0de93b1694c8f789f033e04620cf5b20da1bda7c0cf8125021bec8758cd31bb13e0638592810336067c7c08c411d8a39b468f8ddf0e0d347e38886e5033e39143058d1f20e1377e0cf819b25023e046208ec51eb6377c93f86f321ca1bd293fc6f91cda1c4437286b31aae1bfc7ad86f7250249fc37a92ab084a49bc1da870921a612e46b3526f8d661c44927904f1abe49bc60d8c812129359e7ad86f71ace3594715822f16ea0da476a8f2aa4ff1bec93f86f49bbf1c44372819f03364a047c08c411d8a1acc7368f5b0dee4bb46ef86f320c21bfc6ee81331825418637d8f7d0de9377e7ad90e50de937766ab8711205634d493482851e560c340408ddc9d8b4a043888cd31bb548969128ec498831c443728f5b0dee371c91f85b50b4e310438490d319ba0a64669907b0df21c443728f5b0dee377c6ed86030bf6182c69a92570e0e3c1c6e1822f1b56493c8278b9d1b523e4c37e91a3194e32048308e831aba0d8c1b290e89f031be438886e51eb61bdc940819b033e3e0487391fd0b6a1c2494b8c491bbe17ec3058cd71b861c1a624d23f1b8e0a6466e8f5b0dee16d438487110dca4a045df8c49251e13a438a92251d2a42bc5c6925723ea190474851fd9f024a040cf8cd30e22377c8fe90d0a1cf3e0494090e6a3fb1be43888f5b0dee377c6ed85fb1cda335c7838f4ea1cf3d6c37b87110df2334c6ef8ed90bf6182c8718cd6a52f484c86992971ebe362c3844c418dca3d6c37b85b522ea434c3844f818e2241ec3728f5b2502067c7c0921324960a5477386f51dfa1bda7c0d07b0df21b947ad86f71f024a5c76c860b21c6335a733cb8d1ccd46ae83d91aa9ff70cec6c34ced94c2422a5cbccc702aa2e645cb8ced075e3fea64ac8e901d223aa632cc5f18ca4872876cc5b18c24872903ca3523394a3e273928e9b6336c437d52d398724b4a842c7130b5a409a886cf0f2219308e6118e1a979736c437d4f439e861c527b9cf730e2142e685c87109aeb316c6ba5257a0f6495a969cc3b25a535e668c8d7919814606379804d23413dee01e86f3078e1bd2866cc05219939e691e8e949c5f1bd476d8e2f0df61b8473c870721463dec90790149cf339e48c086f51afa3b6c71786fb0dc22f2c80a920f1c863b6430686f91e0e42125e5c6f51cf2169c3708bcb0c1a481c37e8f6d173a30cc3b88d9125161bca903cf4b0b6a1c242d682030b4e371c0c18fe1240e1bfc8768c95188208d414e50eda45a1bd25e5cf4b0b6a1c242d682030dea169c6e38e430d0208d414e8b9d0dfa060c90386ff192a48b25cecb9d0de93dee73c86f50b4e1b8430586811ef61c540c486fd173b19649164f7b8dea169c327922ca30340340d38f4b18913b6e73c85a7239648b437a4ff7875e035437951099b7e1bcc2da91091fed38be7be86f4982f1c1c38481ab21c230048595085a10a044273cc6f7196a39e437a50579d2a32141ac8f26a5a74b4c87c86f69ebb3d2c0c28f5c9efb0f247be52db8df64b6c7bece790ded39566f18fbb132a260c7768e551e5149de38a8711063249dc1418f7d1d2949de38a87110632351482d835917de49da906c6fb0dfe04c48318db0997b04cc74a4ec59d8a321276ac6fb00ee3b52696c7010312405275ccf6d1b723ae2845d08b1a5a32f490651d98172476437b4b9b9736372a61bcc39186e48b437a4b939726415a843c7110dea4ad437b83c9241e1bea842d12f25b539a67e08df522f626f269dd1f521d63642937d26f0d653a7e37a92b51d3d44d689a886ea23b3d6c37b86ff09d23624343911ca437486c37c4ca98e1229b465452eb92f62ebc4bc50f990de43e44364ce79a42498e51b8a2f149a498a8ceca4b14924a745174cb79bc232dc38a5267996a1bdc37d8cd3081e499a63ecd6b1a8940268048712a47f3d6c91f4f4384d63d0a829cfed1d2136c664292232319431e86386f91ab636c28c6c137231935a6389830d04ae35a292ec25724b93c1e95a8f070ded48b61df922c9ad335a438951558e263d5c6d151318db244c28d6d1ad22a9445688a86f69b6f342c80d8d19124e37cc4c38de31bee379c479890912463ca44c18fcf1f92381451a8cc3131637946f68cb31a2e3e6c6568a391f623c3c7ce8d731aa648e46db520f8dea4ad437b920f21d63bf288acf4d222947b672d8eeb0e0e08d48704c498dea4ad437b84250dd2144289ad13510d944266e385ad053a3ff45e48bd5244533e690786f5256a1bdc8758efca18715dc1f18c32a3e71bd495a90e4a41f1bd495a80d521ca1bca93ec7331a91437e86f86f89833484c2a98e6aa1d70c0438990eb0dd21c2a609d28119a6)) (q (ReplayFast.packedGroup 6 0x352c88e8da30df94bce7be86fb25e6483c38852f39efa1bec97990eb23a54bce5bd92f30c1a1c2a979ce4323ea474a5bdcb7b1a3e4bcc38891c50e16474c8fa907921463c1a8e2d2b51efa1bec06a8efd0de52dee97786f91efa1bec89792ef16f63df437d91d323ea10942888e7b1b764bcc3888f810b121c1c68f91c52056044476c8e4f1ad62e8c6698cf4974739ec5d18e992166301413f8bfc96f71c2c5bd91f523a52dee95a92ef16f61be46dd92f30e2216243838f7d1a3e471483d84251c5e4b6c7ad90e524de0da43798cc721c60ed47488b971746305a5bdd2b525de1be46dd92f30e2216243838d1f084a32d47178f5b16f649ba979cf7d241e1bea68fd2ef1a3e36ea815d2ef20563dec3834b979db2484c7af52db9b8e0db4813502b8dea16249078710a4d34ad444352efa56a1bda683cb8f19d6249c6f9898d13123ee46f68cb31f2e3e6c6568d0713063eec81292ee9a1b1c1c52091611a194bb6319870aa3c3478437c523f83063e027fdd07b1ff54bd688592f5190939164988df2a36b0f748da4da38df639f43998f329dfb0f1c37b4cb58c821bec65a86f521ca1bcc06a91f5196a3bf437b522594c249e2693cdf31a4e24cc90f892299cf2c7c3858c6324523c846734fe98e161c4431e86031fd238bc76986b70d653b0e1018ec304aa4892701c27f1a8933b66558cec9e0f1c1c7838110a24b242448589011dda4c0a8e9cf7d196a1bdc66983c723a5337683d903d1865434e37090d299fb1be42228cfc98833f2c93ccde115be49e27adc7130dc238bc8134e6996e64c0c68d8fd51e2a39a2736c125031a40527d3cf0f0e1245a45318fc5181e4c0c68d8fd5130a3f3c7e48e05146a38f46908bb11f4e43fa928c18f016e3e02861d0c30de93e067c081a6a4e349c47214e9f8e023a7c928870a9c2335ac7a14f81a016347e68f86f8a35747d48d54d1f9a3e1c2c7c08e111cda47d46648f5b0dee0ebc3798c410e221904669916c9883310466e4e6d99923d6c37b84151cd9384668f8f8119923d6c37b8e11224a1c2c0cf8e031b4639146208cdda41e1bea722cf5b0dee0ebc379870b0e22391432086fb01aa3bf437a4e458e121ba438890d31eb61bdc1d786f31c8a1c1c0d58ffd19ba48fc97686b324d2438c76c902b1c8549a683d828524d234d266ec03d19ba0a6414a86f517aa08bc96d8c8501aa488c5cb4e459c8a4bcc14a4da39c063d6c37b8e110e12332437491f506d238ac3838da30e224bcc5eb4da3a1d6310437d4f819a3e1c4c7018f810e221bd490791a89c0735947014f81833e066c68f8f811b461c2c37787130dea4ad437b92a10e124af48438eaf0c1617ec38391a9246a0d7c5eb51a99efa1bea757cf871d5d2f5e8fa8cc921a638ac14a87070c1646aa843d1f50dde067c6bf8fef23560a526d1c70b0dde1c4c6648d651b46421c95083af0e121bcc8698cdd05322f5c37a8f7d25331bec911916ca10f4ad437b4f818e26347c7c09087253246a4705870925424ad437b51a9a5321c2c3788d1f033647d48d492a10e1241b437d90eb25e61c1c92591f51f0e31bc30192359992449491a912f075e05048d051a9a56a1bda94ccd1f03364a648d44eafa0da1bea94cd1f50e161bc482a8f5f2532180c85b8eaf1f261bfc814834d175e1c5465a8dc9225e1bda8d4cd1f256a1bdc6698cc9075e1bcc8d4916c9d5f4154757929918553e067c09086a3533df437a4f818e16154c383854d0e121bc43898d1f0336067c95a86f725da3e0437d91a91bbe1bcc01e80d520563d5c7058f870c0617ec664923502823d3a705ce0b0e253d5e37d80d51eae428437e8e831b56334c6e04ddf8dee0ebc6644f819efa1bd268fcd1f1efa1bd268fcd1f0e221c2c3778f810e261be40cd819f1bbe4a0c9098f5f1d5e4a646338d651ef14a0e6e38cb50dee1bec388870b0dde1be4941842b1aca096c384854d2496175465a86f70df64a048038cd318a6376437a922d188a34ea941cdc70e161bbc37c8d6504ae096c126904f0e124a0c3838f670452321474f8511200e304c268928c9ecf095c6b28dc70dee0a5c37a842521ca144480386f31ece304c26883610dfe04cc7954ddf8e221c2c3778ddf241a317c62e8c6918ce36a47af907b1c1d483665a86f70e221c2c37787130df24a049068709076a4a0c3838b7517120a548538ec51d752e2682786fb0e221c2c37786f920f608bc85286f51d3e3e4c6c485110dfe2e247428f2aa41b1c4438586ef0e264a048698cdd05320a5483d90a5241a1c1c722860b23ea37047488da3177e2e34858520d8e161bbc86982950532337465a86f70df61be494086f5235208bc78384250a22483437981ab17b60ed4653520d996a0f1c37b4b899dbe2e225edc70b0dde434c65a86f70df61be494081ab194e1ddc5ed4ca78e161be4927904f1ef2322c8d68d891da63bac72d8ca7241a36ac72e8db497b706ac6638dc31a1e3ff49118bdb1e55377e65a86f70e221c2c37786f91bbe484c7af8eaf2532319c7bc83b521a61c226efc7110e161bbc8b58707196a1bdc37d87130df24a046ef8f5f1d5e4a6476c8c671ef2331c3bb83b50de61c2401e81ab235236ac6008ba49bbf1c4438586ef22d61c1c65a86f708561bec38986f92502153438491a91bbe1bcc1d790df226646b46e487151c1a) (ReplayFast.packedGroup 6 0x409c73d886f1b2e406c68c8ceb1316303c6888909125237cc4c38fb9211e3ca44c18fbb1f6632cc68b8fb7195a1bcc7f68cd31fae2b7c6fc8a6d0e12325484b8131174e2ea498186fd13261bfc4dd90d7123237f46928e010e2a3dec01a8de7147e32447d3529b8e2635746ab90271b8e3f5c8698711241e1c046fc87090dea4a6c669911d23e63d7c379923d207a45d414e81992222304c7f68fdf1e8e38dc38990270dea3db49378d5d182238cc23586bd1da538de09f86f30e121c5473c8b99021a37f27a3ccd31e8e33227efc711241e1c047ef8129025638dc71c86ff25963baa609cc13199144468888cc8a07b1c4c8138f5f1db6434c388920f0e021bd49168d5d1aae40f411a870721861bf477f82831c4e333437f81291826332277fd20f0e02448480551118dfa44440968efea537484c101929b20e548be9179194a2231bf474a8715199a1bfc094911099bf371c38486f5207a0e641d08cdb0de61c1c66f82bf035642a41628c0121a9434e869915523521bd28b9c70b0bf645cc76950d3a1a6334c6fc87090e161c4c6ae90271db61bd45b887071b86413c9278c811b5215e491650d38dea434c95a86f2a1a71c2c3898fd7204e371c6fc870921a6464414e86f519a6357476d91ed2302182c2c486810d6e2e7438a86fd1efa1bec67a812d1cf1460638382cb21c1464637a8f7d19a60cec8c8916d0de546468c88dd896e3428c3854bd58c161c1c76c870921c206ac01e82291b5603bc7fe922317aa3d1405b8b749c032d2c7cc91291e2533a6383803d0356035410190f30e02049409386fd21c236fc08090b319d238040a0812916e2460480586ff016e1c5c5da829d180a371c12d9104a3571c447be86fb061a47d438591f30de6447477a8cd32146390c8d592710e0e161464381ab1942096c101829d007a37f46df8b991ec5312e08790e0a22b3a6488a4e758dea39d4625922ca17f26540ae8992a18f1be474c90c6a2bb457461090bf1ed134966fb8fb5137a3f3c69289829cb323ac4748c951cb148568fa8713242a1e3c80b50d5a1aa442265fcdb90f1632fa6dccedb1b71432688e8ef52191385e70b87009fef49347344f6f91d603dc4744eef945207245134dd195a609b456850139bc2404c38a5265a4463bea879d0f30df9349679b8d249f5732ac7d550759e2a3b5c6364dbb9f3e24c437c8f371e52260c7e78fc91c0a28d46a98fc11e2a3f5468d8fa121da4372636d30318d934266848f7d0de9456e37a915b1b75342637d920f0e223424377870a9a1336ec37a510b869239fa7dfcc0f2606346c7ea8f151f3a3f046558d5314c23efc885920523993eae52d8f851f562b8c7de8d211f32342483a8de124c932a67028ca89caf38ac3834d579aae395c38952ef9d321c22683c1891f0149f6328904720ce1c526bacd751ab5414e8fa84b520a63fb493e5269a4d2341a734d2691cd24bba66eccdd25dd3bf61e392eea24b49a489250c3a1864bba7d3d2691f4d4ad695a8efc973b2e749774c37986e4bba884d10925dd3db67b692eea26b44d49774f7b9ef64bba72ad2691ca93d767ae92eea10b42149774eb99d724bba836d06d25dd48b691692ee997332e49774d5fa56a357a610cc2125dd45768ae92eea22b4ad488a4defa56a37ba939d27325dd305695a8c149b6f4bbc9348db6a1f343e49775025a4d240926e2d2691b8944be89792eea5c34b84977508fa4d2423a6c5cd8b25dd4c0e93493029a2349a4688501ba4d2406a613d269184d32fe65f92ee9bf337e49775209a4124bba6e1cdc325dd385670a92ee9b7b36f49774c3398664bba823d04725dd48e691c92eea227444c9774d65a4124bba8bdd17b25dd455689792eea32346449775175a2ea4bba8bcd17925dd439695a90e4a1c7438c97751cda4d247327d6d2691f593cee9348f3a9f4349a47d04f9fa4d23e7a79ad2691e6937d69348df49faf3f5c9774fdb9fb64bba7b4cf6925dd3d567aa92ee9c5738ac9774f4d9e9a4bba712d2b51c493a661da92eea4df16cc9774edb8b4e4bba773c5b525dd3b7e2d692eea31b0ebc9774f5f882a4bba77ac3cb25dd394e3bd92eea23b0efc97751f3878e4bba68fc40d25dd4bce20892ee9cf7103c9774b7b87f64bba803d2b5200d414e82986fa9f470b1c7d14cf9a3a63df418086fa9a4b3ca46928933243e346a6ddd2ef1b763df437d8cf9241e1c4267ccf7d0df633e49778b7b1efa1bec212870b0a2239ec9798f811a3e1c4c37c91f30de64474185830d0c1a47d47278e530b121c1c2c2907b1dea3d7c36092130e2a3d0c701829d25a23a5c8c691891dbe0d7c37e8e2b025a304c6644e0386c2380a68fd2b525de44748fa92f30b121c1c68f84250e161be47ad8ee71db60da4715926ea23b4bbc97985890e0e1c2c5bd860d0b0a3df421285110df641ec88e87130df247cc7af86f324263a6438a91551aca37428aad2b10df6455414e8eef25a21bf474b812d1a913a669778f7d16f6109428886f90df63a647b78e911fee332288ed2ef1efa10945bd870b0a2239ec68f92f30df247cc88e8ef50de63dc438a8fe922613dc695a92ef0b121c1c7b8907b0df61b1465a8edb24de394c6b283b51c5635147a18d511dde1c24170826f05ea0b8c5e58c88a23b1c2c68f8cb51eb544c697792f30afe15e47be84252262)))) (q (q (ReplayFast.packedGroup 6 0x1bd2620c6fb18821bfc37c86f5025245546484c418e22310465f87129df732fc3894d4999a63522620cc4123a61bd2620cc411df639e43794c418df6310438a86930df22dec38891150e1204fc88186f50e1646ac6bf912aa3571c4438586d723553bee66986fb01aa33d2620cc410dea39e437986fb025203546484c418e22310465f8712988339e43798c410d1a334c76d86fb1a121c043888ca101aa45b477d8ddb06c60ca472086d10d65310637d8e790de60354620510b85c2442a73cd2b50de931066698c41169a1bec73c8b7b0e2233d488091bb0d6a1b1437c8ed31a9635fc6c451bb99421bec68487011bb20c348dd8efb06520c2c67a812b025a45fc0c486f91bf22e1c73c89f512f624c490f8cc31316345c4dd8f9b195a2cec388911525a6365c80d8f131f3235341b083491cb2322466088f3194a249c6c48df31afe261c7dc8ded19663ec405b826f0dea217c8ea92b5181e2eb47c682f30e162c7c61e924d12463cd47698ff51e523f54376921313063f3456f92d11f763ed47e48a3f1bce38148864d4d9a1239043804c419a121c046508d570d26334c77d83291c8139e673c8d570d261a346698d090e021c4c650905525023bec1948e409cf31bec5bd91031cf2334c67a4e79a50241527d1c7130dc2483a88ad1150dfe1bd48f98f7d0de61bec09480d51921445637c8c3b0de930e68fa8f32a4cb499437d4e418e2a06247204c3d921630c49814c3b987630f461c8e5322294a2e1808710a28f080c968505988fa3d2c27290590d22451a6fccd09202935767be86f499fb33f470250d39e1e34244fa89310df23f1c7028a35240e434c6a990dd1cd1409e3898e991dce401a842c7130da6483a7adc6f314aa445c8b481e903ce488c67951299efa1bd292bc29324ae3d0c96851a38e2a30141ab826f23460602708cd871c22403a94ecf7d0de92e665cc8b8d1bf94606383823523012e4e5c98c09981205aa907d20f0df14a6e1d0929a9923334c7be8cf49f633ec4648929d146d434e62d8ce69b6f36dc690520fa41e1bec7be86f4a41f483c86991290e223d6c3854eb985063512894cd0921a644a438a86f51d7234b437e4eb99d7224048948f131696483c389908521a61c2c7ad8b3d1f32342438a8e170dfe409c93789f5137624c490f8cc31f2e45ec6cb901b1af2249c6f9898d1f3632b46f08edb244235746ab8adf1bf229b4384885f181e344489289231e5226246368fb91f6637dc6598de71e1e28e47d891f30de64a2c3838a3f1efa25ec4c18fa3132630c471390251cf23f2464c92051c0a321c79d920723f63f045329263195631027d1c7090de648f437f921f198645ec6cb901b1af2249c6f9898d2442217c6078d11224a248c79489891f7231b47d98cb313763e5c7cd8cad1bee379c51c8fb11e1e378456f8a6d1e2e38149038a651f8a36847d1822b1a9a45dc88b922d14be47ec79f8a2f1fa629145718a5b1ff13e8e379870914da330c6cb901b1af2249c6f9898d181e344489289231e5226247dc8c6d1f6632cc6fb8de71e1e481c5328fc5146a48f47cb8f9b195a28e47d88de115be3e8c58f8be1221a443c96b8fbf1f5a4734912ccab244931067e28a61188136866f0922115be32649028c871f3e47ec68d8a2f24c63f545228f1514c2368493c4cfd93263c5a75cc70b0e26421468490d322521c5470b86ff204e49bc75c8d5d0d163b6c6e38df90e123d5467e86f322c633749768ed3242630d474e829d1afa09dc73c8c99190e430c1ca839f19be331c82791e109a643da861d0c3230144a638990271a1244a437f86f5241e434c7b2901524de3b6c7be8f4b19a647cc88e86f301aa33d47f692fca537430c916520f9a121c02869d0d30df63df437a50d3a1a61c2a636cde31f76264c4c28c3118d9488691086f4a1a7434c388920f0e024a6c38990271ebe332425c897b1262240473d886f1b2e406c68c8ceb1316345c6698b1f024a049c897926f1db63f5c56f89f5167a37e4536870916961bd46098dd9244244748f9830520261bcc8f68ba70332448437e899310be37946078fb71a2244946568929211e37cc79489871306378c7e78fb31f6a32cc6f38a391f62333438a8f131c1249447cc89bb1e2e38145f09097221e386e87f8c271a4133368698711241e27d4380929b0e26409c7af8cc9097225ec49889011cf621bc6cb901b1a3233ac4c5912f024e04946098fd71bf21c246ae86f523e61bcc8f68ba72242264c6f286fd24de3b6c910819910be303c6889125125237cc4c38de31f6632cc68b8fb7195a334c6ec8305211e3ca44c18fcf1f6a379c51c8fb1245a327c1838fed249e371c56f8b3d14da2d2c6668e1b0d7e435c4de8fef21ea04cc7e482991c0a4bd25d3c7131aba355c388920f0dea47cc379902724de44748098cd30e0237641828edb245a48844bd89311cf621bc6cb901b1a3233ac4c58d17163e3f5c56f89f5167a37e453687091696402c05b885f181e34444848929211e37cc794898713063ee47dd8fb71f6632b46599097174e333435f86ff137a43d40948df71326379c7e78a39184e3f247d88ca9221d2e9e3888307060a483c49889f5167a1c2438a8f13231243fc7c68f9906620ccc18c90bf1a4240848708c891f9e3a548fd8fb5026628dc6f38f171f6232a284bc97b0e26) (q (ReplayFast.packedGroup 6 0x1c443858e9f0dc241ec8b98cc91cf2335c5de830b06c640cc7698d6b0d864b22718c29315be1c443858e9f1a121c0405f8291051633b442f86f513ea456c4dd921f1262330c823890122f6365c80d8d19124e37cc4c6912912f6261c7dc8ded196639b49288de120f647947798d35181e1944688912512463ca46368df71bce38c46268cc7231a1bcc88586e11c86388c76c8707045e00f4733925703320442885d18d198e1c443288f130dea3bcc536870910be2cec58f8b4d22163e6470a8c331fd6334c9168dfd1e6231045d4910f1326386a70ad18d0dea3bcc536870910be2c7c38584c30982264c4758c271a422c5c58a862d0c5e3852626c70b208e3a7c37a8d7d23ca41ec69a8d090e0202fc1458293225225ec928915b120237848f9927b8e2234244fa89bb243e24c4661917b1b2e406c68c89271be626344c38fb91bda32cc42f86f51de6303c688912512463ca46368df71bce3c3c3288f1314da1c2456f8f971f3632b47d887011cda2cec58f927b1e9a2e748038c411bde474c6268993169a442c1858a571e2e3e648878fa714c638146138b831f8a28d47fb8bb0a4f73bd437a4e3181aa4ad43794ced8dea33b406a91f30de533b664886f496eb330c6cb901b1a32249c6f9898d130e3ee46f68cb31bc637dc6f38f0f240e29945368fc50e12096c59d87111bc22b7c5ba82990e0e28fc1008e23249a1b845a6910b1f32443c6138fad239a33b28add15b0dfa1bd48d4812922aa324274fc7110e161bfc8ad86fd0dea3a7c71886030bf649ec7c9905525022e446698ecaa4f71bfc93d81291efa1bea718c6ff0e223a7c8ad86fd1c621bec96c812924f538c67be86f4a5b31bfc1a6871122b61bf40c9907b0df604a496c8e311d223b2c8fa8bbd1ff62e2c7088da4a5b31bf4094928125b2486482a515ba2b647d48e986f4a2b71c44385907b1a6a35ac328834d0e223a7c8ad81851a8a0a0c83350478e221c2c83d860d1a121c048238d351b0e35ac94e86ff030a0d346a2828320cd4a7683d870b253a1bec68487010e22411c69a8d6b0c1a361c85286fd188245fc0c48d7d05060a2c14891d9206a384460286f51cea351482d86f3177a0c2c1d0906506be42cc65287071d36322484e870903562fbc6da50a5a53a25ec90f87110e1624c4661898b22f6365c80d907b0df63424380860d208e390c3768adf167642945a68d871e263e6469a89f51a2e2c7c6f08eed217235e447990c7124e1c246f989871f723edc6568caf2502113c228844522be1bcc6c48f21198e348437a885f1de6303c8928e551f6632cc7d892850e0e08a411781ab20ae26ec6fb8de72342384470f818919f9468611486f3253a1bec91191a0a0af1bcc6848701030a0d3482b8df91e4e477403b8d0f175a40e4679803b242d4a1637a907b208e3424380871121721c2c69a83a1186612f425f92851ffa419c0c282831e4d3ff668f8b9a995f41ec82390b9216e1c44385907b208e4a7437d90b9218e1c2459d90a5169a18346c38f131f32390c3768d35194630943798cc9203248bc65787071ffa08a4958922322d932be37a83a1195e30ca7fecbbd198e1bcc94e86fb1a1227d44bd921f1262330c4c58d1722f6365c80d8d79124e37cc4c38fb91f6e32b4384825b1dda23cc56f8701163e37843838a4104521d6401e8e2b0dea217c7fe835f1de6303c8928e551f6632cc7d88ec7050602fc05b8f27031206340c2899313763c5c6fb8e051bce4bc40688bcb20763d12763c7070de63b1c06a8d0ea08f47d481a4da59b4a321281ad1d30de9429694e86fb1a121c44385860d20f61b847c38e431da6429481a863f0c7a1a9436190470dfa3ccc37f8e79216d411e6b58701208e49f40c2834d1d7142ce37e86fb0256034c6484ca59876431c64f8ca51b623222836d06d0df5489e95f8f80a3973e8c12d907b19a6472c38382030dea161414e86f301aa3e8c75291cb0e0e00f45cc81ab244d472e2c486f4a44f3e8c37980d5225237641868ea520f6080c01e8dfd0dea489c8e58ba90df243846df90b323022f2417086ff190a30ec7ee51818de603548948fa30e0e080c12d829d2302496c0d58e7d0e2a3a5c752920b197939f637980d51a121b5c7b98e4f0dfa35ac95f8e7d19d23d9292dced921c12e4e1378e9724162f2a612d18d18493c168c68d88a42b334c7654d899b12413a6a4c697208d440e3848c3b987648b288ad1e52459364618091f51b2139e673c928119a637626e0ccd31cf21c2c913860b2502370273ccf7d0de92e467be86f49c6b38d45cc8dfd172238ea832d06500821c1a620cc411efa1bd2620c6fb1a121c046208e790e263b6c88a9103025a352437f81831e6647d418292151e0a355c80b4f058e2a0c7437f8f051726496a6a4c6fb222a440c0968e790e263b6c346901723ea352288ad1150de647cc37a4f3399a63cca88acc410df6445491e8708a2071bec6848701188239e43898edb1942321488186f3197e06240c187150dfe485477d9092a2071be468487011cf21c4c76d918d22061bfc91f8d7d1c4a31646698c39202d32fe62083231cf21c4c76d86fb1a121c0465f86ff0252368c8fa8305242a405c6ab8f051c62389c92d8bcd1811440e5bd8e790e263b6c8038e530de932fe73c87131db61a3480b91f5197e424a73ccc4119f2) (ReplayFast.packedGroup 6 0x44b490f90750e163e8c498890122f6365c80d8d19124e37cc4c3885f0dea3bcc6078d111212248c7948c6d0e2a46a467c91290de634d46b5929f137637dc6f38cc313163ee47d98cb31afa479461d870904b6035473690471bc202fc05b836320f21bb456f927b2216324283cccf90dea1c2c851907921c1466e684919d1e7e1c2c7d18715208e1bd489691a90de635f467c91e518761c2412d923b243e41d4498890122f6365c80d8d19124e37cc4c3885f1de6303c688890912463ca463691291a6a35ac94f89bb1bee379c661898b1f723ecc65980d51cda378405f80b723a60c2c8cd8f431a8a0a2413782871d2e2b7c93d8bcb1d4a331c8859189182e1b8472d519ba25a1c2c7d186f50e2a46a467c91290de634d46b5929f01aa334c8cd8d09233a3cfc89686f519f21c2c8f28ef51e9a3e8c64891151e96487c83a8931120245ec6cb901b1a32249c6f9898710be3bcc6078d111212248c7948c6d137637dc6f38cc313163ee47d98cb31afa30ec384825b1a6a195c7368de1017e02dc7ae8bcf20b2372c62f8c4f1b52401c3768adf221548ee186923aa53f467406a8715030a0d3494f8f431a8a09bc74a830d253144b637a912d1efa1bea896c6ff225a35a489486fd19a63b2a7b9ccf91b56393a6b4c6f501aa47cc379512d8dea47cc8ce8f3f0e161bd437f912d0dae1c543708d691ee63bf43838fa3069a06148238de119f22cec7898b4d1f3246fc56f90751a2e26f4498890110be3bcc685901b1a3233ac4c58f9b195a479489486f3230200f45358f7b1e4e35145f990211a6a15fc87c8c0f1a2224244948e45130e3ee46f68cb31f62324409890bf1bc637dc6f38c0705920c2c97b8dd517da4ac494c828f1c39301e79f8b1f1202423c87f8c891e523484603898314aa47a294fc13300ee33d277ed19d1f460d340c28cf90b123bf469a86f31e4e3dee74a8e9702663a927b9c6f501aa47cc379512d8e161bd467c90a30e0e44b47b98714a25b1bd43858cf921461c1c8968f738e1633e437a8f730c06194469a8fa323e6474c88a8f7b07da1bcc1858c4101aa32446d58fed253d44b68ce870b1f461bfc0c2834d208e1bd48df9129225a09fc66991f323a6325c379830b061a035469c8133192144b68ce8f3f1e261c2c7d186ff030a0d348238de10dea33e48518707225a46fc56f885f1de626f483a893116762c7c4808f271c9e180c86e8f8f0e1245748e99115169a35a41858c411f3249d45f489931b6d3e3e12d8203053946fe8ce8fa319f21bb414491bf1f1e1c5495f834d1e4d30966128f0496e72dcc9818b1f1202434c6904fb39bda3ecc4de921f188543b648090ed1862264c7e789831e52248c71f908ea0eb44a44bd4d999e7e330c4c58de51bda32cc5c789271be6261c6f18df71bce3c3c68b8d99195a3ec483e901b11e624244918f2913063f3c7e48e05240e28d49318d5323f63f0487c90749887248c6214f3f9a1227d28cecd090e013e1651a920714ca3f147c24c439f76310c4c14f859bc232ac52d8f85233a298479f8f3d15c22c7c3858fd31f562b8c8608fbd1e723c0a8add22923f6444a71dcf3b1f8146d67d98cb2a19301dc6e14f5d9e9606247ae90c899f31bd467c870b1f4632d43894cb98dea30dc65c91b51c753a7e74f8cf90de9411e74f8cf90de9339e3838a3f19cd3a7e74f91a90de93a7e388870b1d3e34244fa870122f6365c80d8931243e411c4808b3b163e378489492511cda456c4bd89bb1b22341c80686fd1326049c72f8b4d22e64ac49708e911bb22efc5c68c8504522f1c5e186f510be1c1c51f8847144e47cc6ff8c0f1e2634448928f991e2e38145178a45216a2b7c97f916aa16b330c6cb901b1a32249c6f9898d130e3ee46f68cb31bc637dc6f38f0f146629245328a611a5e3e5c7cd8cad1f623e7485a908b1a423f2c58b8b151f820bdc78a924d1faa3e7c68d5173861647d472f8b4d0e221c2c74f8d0913ea1c048ad89bb243e24c46619047120245ec6cb901b1a32249c6f9898d225225ec4c38fb91bda32cc6c88d071326378c6fb8de71e1e403409386fd1f023e5c7cd8cad1f6239b49288b3b163e378483d92e122e61bb436b8adf1e261bd442f8f9923e63bcc8f28c0f1a22449478b8e05240e28d45328d8b0e1229b45ba8be104b63f145e0828104e6443c7508f5b249a309c7d68bb09b1730ec37a51739d3e1c2c38892e123ea41ec72191730c16362c66b87070e12370c0a08cec9cbf1c443858e9f20f61b8472f91f506d20dac72191730c16395c66b4e5fa5c244a46698dd89b231bd46c88e5f0dfa38c48fa91d29b231bd46c891d29c631bd43858e311d3d364637a870b1d3e47d46c886fd1c63479461d8e309b231c2c74f8d0919da0c2c5a6829315be217c37a915b137644a44bd904713ea45ec6cb901b1262487c4808b1f1bc241ec6208c31025623cc87f890912463ca44c190251f9238149168d97203634644938df312f6261c61888f31212248c79489831f7637dc6f38a35198626347dc8ded19663c3c8fa8f971f3632b47d88b3b0e223aac8f28c0f132a4c0c68d8fd51e2a3f046a98d211f323c4c36b864f1b21397e37a91d323ea397c67692ef1cf1397e38587110dc23a7c148828b20f647d41b48ced22e639e46638e991c56397c383922f0c16370480c90b69cf3))) (q (q (ReplayFast.packedGroup 6 0x3f6c945830d1b421c2c30691371ef63c4c8e590471d3e3e645a686e106d6390c97685890afe484c38382951ac238ac6be8c991bde321a74fce9f23ea1be47ed928b0e1618348e5826f17721bf48f98adf1bc2411c58f92eb1262487c661898b1a2e264c6f28fb722f6365c6bc89271be6261c6f191b51f623bb44798ef306160c347ca89bb1d663c3c7ce885f181e449478b8e05146a34bc7e08f151faa3cd496b90ff1a4235cc2c4900f218e1c248868f8f147d34be385860d23962b7c6f086f9163e481c51a8cab14ca354c5308d211a5e2fa468684510b120e84238900f098230ca74fd1f50df23f6c94586fd0e1647cc379860d23962b7c6f08b1f25d624c490f8cc31316345c4c98de51f6e45ec6cb8d79124e37cc4c38de3236a3ec477688f31de60c2c1868baf190a3e544dd8eb31e1e481474f8db11dae3f5487f91251e2a348478b8fc11c0a311a74fd20510be3cd26fac85f1be9472e2c286ed1c85467674c904e9f6b26ec6cb8d1919e2262c6f28e4711e6242478b8e051f6936868e986f906d22d346d091f51fb64a2c7ca86ff233a472c67c8f131f321c5474f900f1f0e0c3477a8cb713764bac68b921f1262330c4c58f9b22f6365c1af8beb25c23d5437990c70e1229b4170870b163e443c376923b198223cc56f8d7d124e217c6f989871f72391c7d88dab0dfa264c7798b9d0cae378c6078eb3224a3c5c7028d491eea42dc80c922f1f522dec62a8c4b1b963d2c80a4fa99fda324262acc5514ae3ea46698c911a4240e45d490fe9a931bfc2288d491ab5312e37e810f1896336c84684c1097a12fc2388b9b1ae936ae38a8d6b188236ac6b88e41173a043471a8f431909431e86386551875472e6d091f51fb64a2c7ca86ff0af23d548e58c3b0e113e1e6d091f51fb64a2c7ca86ff233a3e1c2bc8f950dfe3f6c7aa91cb18761c228e5d1cb0e154676304860108da42da6d0d1f50df244b49458f7d0df53e165cc8cf4a26f183436b9136a0f741ec7c24f3f9e7e3682720ce412339472e8e5919c9a13342470b52699e7e49a2734cf3f1cd139b68ce8d091cd94946928919c9a5b342469651d9a3b246726d5cd091a5949ce939919ca2ff34248bf4e059e7e3812613cf3f184d43f687e919c9c1334247044f4b9e964672878cd0921e13f867f0919ca39b3cfc8e64f99a0f63e626facf3f1be93f0679f8fc099cb33948ce4c37830a46728e3c1272339393e05f919c9ee702dc8ce529f833246726b8c189233940566849014a01734248054d5b888a356c6b88657201d33e68fa900f0f1a3e1a7cac6f51efa1bd47ca86fb2516474a7b2ce3b0df94bfe7678d209f2b1bd47ed870b1f2a1be489692ff1eca44a4306913719f235ac94f8f550de53d96684919d0dfa3d94094810d020604243858ce51ad63dca97fcd090dea1be47ca912d25fe1bf47b281290212324297fd2ff1c9e0c3418591c70e161b5c3708c371a121bd47ca86f9225a40543858103021a04246d58f7b0e2a3bf47769129230248544c94f7b8af219648075181a0f63c4c5a68f991a12467479f913514821c1c38a834d0df2411c6f09015163e1c2c7ca912d02122b7c37a9129126241d466991f3192248b464b86f3230204cc65090ff1ef61c246428d2117e630ec8b08cd1137a37128e3d19d030a1c5436b870a9c9f474c37a4f958dea47d48e94dbd9b2e342c6de8f949ca31bec9118bcb1ca2322267cccf91c9d390e67c8e42a01f33e48074c25860e1c4269ac3050e21419e18c87109d530c6c3884d0785821c4271dc31d0e21406e1998710995b0cdc3884c159aae305265cccb9186536266c486f89e0b3c1437c4db99b721c4a7dbcf3f1f6e32b27cdcf3f1f3632b2685cd0b203541f683e901a9b2f365c80d51b59e7e46d2723cf3f1c8d40b679f902c9d673cfc7594dbb8e261b9c9074f099e7e24c46cb901b1e1224247cf8f371e52260c68d8fd51f9a3f246dd8e05132628d46a98c311c753b3e79f8ecea26f33e489b4fcb9dde3f2a728c0df1ca141ee59d8cf9167944b68ce912d0e161bd483d8d070e2a1b5c67c8c411d5248b283dc6f5225a41ec83386ff0dfa48243858cf91a6a195c61286f301aa471c38a8fa3208e4794384923b1c86428c92d523b8de6096c91d86ed0dc23bc46bd82951cfe3a5c74a81ed03d648c475251e58e161bd483d86fd225a419c37f8cf923ca30ea833d19d0e16419c91f8715238e1bf283dd19d225a1c2c7d18cf90dea41ec2bf8585257a1c2474c91a90dfe419c38a86d7244e48fc7c08e4f0dfa3d2c3018e611846484c853925d1b05419e6849066a3531c2c37a912d1f464af43848579187544b637a912d235241b495a9102a3531bd48d4870b0dea466c8e386fd18821b5c67c9119225a3e8c89491f3245a1bcc64f8e7301aa49941268ed919ad471e67c91c69f6b3cfc53690751b2e406c68c89271be6261c6f188f31212248c79489831f9e3ed46f38f0f240e29947e28a351986262c68b8fb91f6e32b47d88fbf1f2a374470f4ed98e16182c8ce8ed901aa1c1c01e811301d602fc3858cc71d32438c384829105262f546e1519b8dea439437a912d2352466c881d19d0dea1c2c2bc91cb2205466e8ce86f50e163e8c38a91a90de6035467c91291a6a35ac8cd86fd188206247a19265193e48b28cdc6f523a634248ce8f3f2336) (ReplayFast.packedGroup 6 0x261c7dc8e471f6228fc51b8a4d1f3a1bcc6f08b4b163e217c6078d111212248c87692ad19863ca47e4870914da34846368e0521fe3acc64a92d717963cec88b928a97c71be44808ca317c6443c803870b204a47d47d18c25210a1c546838dd32472365c479890924ee1bfc90f89231b7226ec37a8cb50e0e419c8aa8f8b0de6217c58f8b4b1e263e645f290ff1a4228fc6f08dbb15be483c894907518b624c48ce8fb513263ca488d8d7124d23a5482d8bf5144d49de3859025200e47d484287150dea32d43838fa322aa3e2c37991291c1230dc93b80772455401e8e986f4a04b3a7c37a52ad8e263b9c95650ed92463ca44c1890121da40928cec7131dce4672630cc6318c2316c90e52ad8dea467637c87131d32467495690171ca6401a661c9011b2e34644938df3130e248c7948c6d1d66330c7cb898d1f363ee47238fb1146649a4524926321da39c290ec9bb0dfe487c480917b1b2e34644938df3130e378c7598a3f0e0e330c7cb898d1f363ee47238fb1243a322c4799229121228cc78b8a491c0a339a738cfc91c0949be38a8cb50e0e3a7c3898edb25361bf471d8e9f0e261c5465a87071db64a6c37e8d71074249bc88e8e71197230cc0968f191d2a4332911c6f3190a488c7c24bbb8e2a30dc69a8bbb04d60d6493b8d452042322480d8c1925f53b7e74f8fa31a6a30943898edb1dbe217c6de8f731c9e2d2c8428f131f321c546f090751a2e49bc9108adf14da1c2465a8a3f1202346458f92b50de603548798d270dfe26f489a8e6d181e24c46889125211e33ac79489291c8a262c4c189871f363eec7dc91b51f623e844748c9521da3c0487f92fe9f433acc38a8c370de62c7c69a8c251ee6393c7898f991bc241d456f8a6d0e123e8496b8fd119aa481487f800f24ee34848b48cd1204a3b3a7d0cf0f1f3a1bcc42f8f731c9e1c546f0912920ea2b7c53687091f423f547e68fc91c0a481c7e28c271c7a498c4c98eef223645da7e2ca6d240e29947e28b1f10be3dcc7278f131f321c54894907515be1c2469090ff1da2463c79d80771f8241ec655911722d229847e54d279d3e3e8c84292b521e624044988e9f0e263b7c83a8edb10be36f468c921f19e2262c68b892724de48848bd8c0f1a22449469389871f723edc69a908f163e30945a58f131f321c546f08adf1b8e32d451f87071e52260c63691b51f623b2c4dd8eb31e1e3e7479f89931c7630c48128fc91c0a2f8474191b11a4249a48fd922ca36335c442f8f731c9e41d45368709162e2c5487f82f902564b5c0b58f3b1f8241ec88b91b122d13cfe78789bb1d3e1c4c76f90751db636f468c921f19e2262c68b892724de48848bd8c0f1a22449469389871f723edc7d88b4b1e263e6438a8de115be29b451f87071e2e38149038be114ca443c7e28fb51e7e443496b8e69239a4892765c85f22f6303c90f86f3163e34d46128f731c9e3c4c7cc8715225241d456f8a6d0e1239b476589931f9e40b47878d531f3a348487f8c95192e4b5c98180771cd23f1c702920720f632ac532911722d229847e28fcb990a3f2c93c4d539f9e40b438a8c3722f6217c7b98e4f1bc241d46a98f6f221e38f41ab8e051f8e3e7c902924d1d2a0bbc8104d5390be45ec607921f1ee6393c6f09075260640948168f0f1f8e381451a8e3d1aa62e0c6fa4ecb8e2a39b461b80d51a6a30947b991291c7604a4765911b1d2e49dc6a28c0502ea3adc1ac8c891d0632b4642816b20be0a74043801325b943ce58f8e9f0e263b6c76f885f1b7a240468c8d35184a3dcc7278b4b1e263e6438a8de120ea49bc9108adf196a28fc37e89951c7635c461890f311e643fc49889091a4233ac494898b1be637944c38de3236a3b748bd921f1f6a04a46728e83181a468a76ec90114da1c2437f89bd226a3acc7368c26996b3a7c65a91f50e163e8c6dd90850e2a3b748c386f91e9235f49538ea924121bfc61087091cd63a7c8fa8fa321ca3594612912917323212610ce9f23ea42147d187131dce3a648ce8c21202e3df437d8c251a6a2e0460a52099d3e32d48fa87131e9235f437c92090e123b9c74c9027202e136482752099d3e32d48fa870b210a1c547d18dbb254e48248948c251d523b747358c8523e62e66379803d0de6488c06a8b9919e9446e03b911a9e933d248f986f31d3e32d48fa870b210a1c543898e090dfe3e8c6128dbb1dba45e480b86f9254e3aa4864904f249e11fc7298c14a193035474c870921923b0a7a4cf7d0df532d665a8f489beb49346fa521b9232486c9004e6b840639aa65ace9f0e163e8c74f8cb50e25401e35184d9200d3a7e74f8f950dfd4a2e7e0907a9d3f474c74f928b1efa1bea74fc6f91d3e47d48964e9f9d3e1c548fa8fdb2516310437e91370e15310674f87151fb64a2c6208c7d1c8633e263ec60d0e153a7e7ed928b1d3e18343854e9f8df247d47ed928b1d3e31047218c7d201e431c38491f51fb64a2c8078d6b19f245fc6be8d7118820c2c1868baf1b42411c8ec8e031cea1bcc1d0906519b61c1c10181ab1d3636fc5f8914723961c2a8a3c1ab228e3e3c5dc8b931ca242741a48d509c8715e49164c7d9fb63a7c6b88c4125160d2c1358c7d0af248b263ed28b23ea33e463e900e9d3f47d47ed928b0dfa3a7c6508e431ef648b2721c60d0e153a7e37e91f50df2)) (q (ReplayFast.packedGroup 5 0x32d43838e9f0e263c4c385912921fa1a1c84286850dfe47d494d8f330df943f637a8cb50e0e3c4c87e90152252043c0868d57209e3a64384918d23e61c546e991d3184a488c650826b25363d946a251d3a3a61bd27afcf5f209f3c4c37a8cb50e0e413c80a90fd1d3e1c4c6af8f4b23e63df488e91d3192247d46128d351fda405c76d926725fa49ba87ec6f51d3e1c4c87e8fe125361bf2827c6f5196a1c1c74f87131e26043c8278cc9249e11447e187151ba6394c7a391f5184a34d493791ad182a405a8f9c6f501aa47cc3794f138dea47cc37980d519223fb474f8b4b0e16474c8fa90851e263e646dd8adf0e2a3e8c69a8713241e402c77a911d202632d4383912920ea401c37c893117d240546968d091e9649cc4c986ff1376318494991132442456c64f921e97d324c437c8b1f23a61c2c74f91f51f4634d480390850e2a2fa45a58f131f32348465a870724a239b48f986f301aa32446dd8adf20163bd488e901320ea345c51f8901238e3b9c80b8d5718c6378494f885f22361bf44c98ef324ea342c5c788f319d624244c589291bca37cc7db89871bc646d47d88e9517e640846a2921b1d5248e460790ed260640b486992d7249a0bbc6444e9592621be4379912920ea401c480826b04de09cc74a8bcb249a04cc8d389bb1b31446e38a80d52252446c71d8f1a98c724c437c8b1f23a61c2c74f91f51f4634d480390850e2a2fa45a58f131f3234848f986f301aa32446dd8adf20163bd488e9013196a1c1c83a8d17147e24046318c65249e30b486e8b8f1a3e3f44678892710de41f44c58df31dae23cc4c3930312123ee479b8d1b1f6e3ca47ea898318da3f348da902d1f623c3c42f8b73025247c44dd8f0896e741d437e89931de62dca773c6f91d3e1c2c8e991f51b762b7c3899085196a3b9c76f8f5f249e3782805d1f51f4630926f0c9310df22d2c7898f990e2a378483a8713200e402c70490f11ae21bfc37e899318c2487478290451b121a2c94986f325e6414c80b5007a00e47d437a870b17c61be46dc9025210a1c547048d7d186e48b464f8c210e1232d43838f8b0de603543028fa3184a44a46698c91192e04cc5dd8c84986f4094385900723ea421438a8db9186e1bd465a87070df23e2c37980d517c63e8c6129129194632846698c91192e04cc6448e95190a3aa4602522da45a1bd26dcd00723ea1bd48128cb50e0e1bfc6dc8c5b23f648b262dd00723ea1c2c81286f90dfe36e44dd86f5196a1c1c7c58b4b210a3c4c7cc8dbb15be1c547d18c25241e44a46518c5b245a327c755921fa0ea345c90f890122f6365c68c8cf113163e6c49389311be6) (ReplayFast.packedGroup 1 0xd5d0df63d7c74f86f49ebf3d7c81a91f51f461c2a7afc6f90dea3a7c7af8cb5202e47d48e94cb58dea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000110100000020000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000110100000020000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000110100000020000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 149, 176, 184, 188, 236] 0x100000000000110100000020000100010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
