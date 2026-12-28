import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1a2334648c5)) (.fork (leaf 0xfe1e43b857) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x105e04406)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdbdb035e)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13165b4b4)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc5d84306)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11be3026e)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xf15db256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x153ea028e)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11c808)) (leaf 0x1fa1f43d85d)) (.fork (.fork (leaf 0xca13422805) (leaf 0x10f617268)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe5dc4386)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1428d4)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xd2d9e33a)) (leaf 0x1722644a819)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x128649276)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xfa5ed25c)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x16ced229c)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 12 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 46 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 62 [61, 46, 126] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 15 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 9 7 (by decide))⟩,(up h 76 [74, 92, 12] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 21 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0xb45612c0)) (leaf 0x3e0400790ec1d034038)) (.fork (.fork (leaf 0x820f418821) (leaf 0x10a60d418)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe05b924c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13766727e)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xccd92242)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x121e3c272)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf5de43c6)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15eeb6294)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xbf57723a)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x114e22442)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12a824)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x149e8c288)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd7da8248)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12ce52278)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xffdf825e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x17aeee2a4)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(prev h 1 2 (by decide))⟩,(low h 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 8 2 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 19 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 4 3 (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xb1d5c2b6)) (.fork (leaf 0xf21dc3a859) (leaf 0x2b7))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x108609264)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x12689c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc958b240)) (leaf 0x15626c4788b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ee36270)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf3de03be)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x10a169) (leaf 0x1576a754c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xbc5712e0)) (leaf 0xfe1ec3b83f)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x112e1e26a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x129822)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x145683286)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd55a3246)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12a64d276)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xfc5f13e0)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x173ee02a0)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 7 2 (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 19 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 3 4 (by decide))⟩,(up h 63 [61, 59, 31] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 10 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xb7567236)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10ce12422)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xe2dbe24e)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x13b66f280)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd0599244)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124e42482)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x165ec4298)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xc257d23c)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11862926c)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14f69728c)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd9dac248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12f65727a)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1035ff260)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x181efc2a8)) (leaf 0x1822e450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 2 1 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 39 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 9 2 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 5 2 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x119882)) (.fork (leaf 0xfe1dc33837) (leaf 0x158900))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106e0640a)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xdcdb2362)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13365f27c)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc7d8830e)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d633270)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf25dd3b8)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x148860)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xbb56f2dc)) (leaf 0x1fa1f43683d)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11161b268)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe75c7250)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x142e7e284)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xd45a1246)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12964b276)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfb5ef3dc)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x1706d929e)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 24 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 6 6 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 31 2 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 3 2 (by decide))⟩,(up h 62 [54, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb65652c8)) (leaf 0xfe1f43d83b)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10be10266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12781e)) (leaf 0x1722a4538a5)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1408d0)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xced96242)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a844)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf75e725a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1626bd296)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc157b2f4)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11662526c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xecdd23a2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14c69128a)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd8daa248)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12de54278)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1015fb260)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x17e6f52a6)) (leaf 0x1722a44c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 1 6 (by decide))⟩,(up h 61 [62, 63, 29] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 8 6 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 4 7 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(prev h 17 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 44 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [68, 76, 84, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11a804)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x2bf))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x10960b414)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdf5b724c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13f84e)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xcb58f240)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11fe3846e)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xf4de23c2)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x15b6af55c)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11d80a)) (leaf 0xfe1dc3783f)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x113e2043e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xe9dcc252)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1448d8)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd65a5246)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12be50278)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfddf425e)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x1776e72a2)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 63 [59, 55, 31] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 10 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xb8d6a2d2)) (leaf 0x2f43e83e07b0e41a82d03a)) (.fork (.fork (leaf 0xca12422805) (leaf 0x10de14426)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x128820)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd1d9c336)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x126e46274)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1696cb29a)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc3d802fe)) (leaf 0x3185309611021c41006)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x119e2c26e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf05d9256)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14785e)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdadae24a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1306594b0)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x104e02262)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1857032aa)) (leaf 0x1f23a45c8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 2 4 (by decide))⟩,(low h 61 [62, 57, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 9 5 (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 5 5 (by decide))⟩,(low h 67 [68, 65, 75, 83, 99, 3] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 24 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023f47c8f5)) (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x106605408)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xdc5b1360)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc6d8630a)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x138840)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf1ddc256)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1546a128e)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xbad6e238)) (leaf 0x1fa1f43a85d)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110619268)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xe6dc6250)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x141e7c284)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x123896)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a276)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfadee3da)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14f8ee)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 24 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 6 4 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 46 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 3 1 (by decide))⟩,(up h 62 [58, 46, 126] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb55632c4)) (leaf 0xfe1f43d86b)) (.fork (.fork (leaf 0x1821041e821) (leaf 0x10ae0e41a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xe0dba24c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13866927e)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xcdd94242)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x122e3e272)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12d8aa)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14b8e6)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc057923a)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x115623444)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0xec5d1254)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1458da)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd85a9248)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12d653278)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x130830)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1538f6)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 61 [62, 63, 53] (by decide))⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 8 4 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 4 5 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(inc h 17 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 11 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb2d5e2ba)) (.fork (leaf 0xf21d434859) (leaf 0x2bb))) (.fork (.fork (leaf 0x10113f) (leaf 0x108e0a412)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdedb624c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x134e6227c)) (leaf 0x1f23d4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xca58d240)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x11f63746c)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xf45e13c0)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x157ea854e)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xbd5732e4)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11361f43c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe8dca252)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x146685286)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd5da4246)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13c848)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12f82e)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x151872)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 7 4 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 19 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 16 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 10 6 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xb8569236)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10d613424)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xe3dc024e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x13be704de)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd159b244)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x125e44274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14d8ea)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xc357f2fc)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x13783e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12b8a6)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x15069928c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12581a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12fe584ae)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x131832)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1558fa)) (leaf 0x1722dc548a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 9 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 5 4 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10760740c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdd5b3364)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x133e6027c)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x120810)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x11de34466)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf35df258)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x156ea6290)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xbbd702de)) (leaf 0xfe1ec3b86f)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13583a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xe7dc8250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd4da2246)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x129e4c276)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfbdf03de)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1508f0)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 31 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 19 2 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 63 [61, 59, 55] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x11b806)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10c611420)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe1dbc24e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13a66d280)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x122814)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xba15429815) (leaf 0x124641274)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf7de825a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x14c8e8)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x11e88c)) (leaf 0x14621c41803)) (.fork (.fork (leaf 0xba13425845) (leaf 0x11762726c)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0xeddd4254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14d69328a)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd95ab248)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13d84a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1025fd260)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1548f8)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 14 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 65 [67, 81, 1] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0xb3d60234)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x820fc18821) (leaf 0x109e0c416)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdfdb824c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13666527e)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x121812)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x120e3a272)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf55e33c4)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14a8e4)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xbe57523a)) (leaf 0xfe1bc2f83f)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x114621440)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xeadce252)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x148e8a288)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x124898)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12c651278)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfedf625e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x1528f4)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(inc h 1 1 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 4 1 (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xb9d6c2d6)) (leaf 0x10817b)) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e615428)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe55c3250)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x13f6774ec)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xd259d338)) (leaf 0x117195)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13b8c6)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12e82c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x14e8ec)) (leaf 0xe21a418829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc4581300)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xf0dda256)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x15369f28e)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xdb5af35c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x130e5a4b2)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x105603404)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x10a175) (leaf 0x188f0a2ac)) (leaf 0x1822fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 2 6 (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 15 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 5 6 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 46 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 12 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 24 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1c2364688c9)) (.fork (leaf 0xfe1e43b837) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x106605262)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xdc5b124a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13e84c)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc6585308)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11c63126e)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf15db3b4)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x153ea053e)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x11c888)) (leaf 0x1fa1f43a86d)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10fe18268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe65c5250)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x14167b284)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x123816)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x128649490)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfadee25c)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14f86e)) (leaf 0xfa1d41e835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 12 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 6 3 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 18 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 46 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 41 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb4d622c2)) (leaf 0x2003c8760e81a02c038)) (.fork (.fork (leaf 0x1821041e831) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe05b9370)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x137e6827e)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xcd593242)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12263d272)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12d82a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x14b866)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbfd7823a)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11562326a)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12a8a4)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14585a)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd7da834e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1005f925e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x153876)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 1 3 (by decide))⟩,(low h 60 [59, 58, 64, 52, 44, 28] (by decide))⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 4 4 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 11 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xb255d2b8)) (.fork (leaf 0xf21dc34859) (leaf 0x2b9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xde5b524c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc9d8c240)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xe218428849) (leaf 0x11f637270)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf45e1258)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x157ea8290)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xbcd722e2)) (leaf 0xfe1ec3783f)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11361f26a)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1298a2)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x145e84286)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd55a3344)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12a64d498)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xfcdf225c)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x173ee05be)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 13 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 7 3 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 3 5 (by decide))⟩,(up h 63 [61, 55, 31] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 10 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xb7d68236)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10d613266)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xe35bf24e)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13be70280)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd0d9a244)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x125643274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf85e93d0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x14d86a)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xc2d7e23c)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0xba14426845) (leaf 0x118e2a26c)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12b826)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14fe9828c)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xd9dac356)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12fe5827a)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x103e00260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15587a)) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 9 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 5 3 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 11 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xb0559232)) (.fork (leaf 0xfe1dc2b837) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x107607262)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdd5b324a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13365f4bc)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xc8589310)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11de34270)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12c828)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1488e0)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xbbd70238)) (leaf 0x2003e87a0e81b02e03c)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x111e1c268)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe75c738c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x143856)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xd45a1340)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12964b494)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfbdf025c)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x1706d95b0)) (leaf 0xe21a428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 6 7 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 3 3 (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 10 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb6d662ca)) (leaf 0x1f61fc3e87b)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10c611266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12789e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x139e6c280)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xcf597242)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13a8c4)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf75e73cc)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14c868)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x11e80c)) (leaf 0x12621441803)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x116e2626c)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14ce9228a)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd8daa352)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12de544a6)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x101dfc260)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x154878)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 1 7 (by decide))⟩,(up h 61 [62, 63, 125] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 20 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 65 [66, 73, 1] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 11 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11a884)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x63e))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x109e0c264)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdf5b736c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13f8ce)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xcbd90240)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x139842)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf55e3258)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14a864)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11d88a)) (leaf 0xfe1dc2f83f)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11462126a)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xea5cd252)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x148689288)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd65a5348)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12be5049e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfe5f525e)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x152874)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(finish h)⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 7 7 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 63 [59, 47, 31] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 10 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 35 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb956b2d4)) (leaf 0x102a03)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10e615266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1288a0)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd259d244)) (leaf 0x10e195)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13b846)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf95eb3d4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14e86c)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc458123c)) (leaf 0x15222443885)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a62d26e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xf05d93b0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1478de)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdb5af24a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x130e5a27a)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x105603262)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x108175) (leaf 0x15687c)) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 2 5 (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 5 6 (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 18 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x119802)) (.fork (leaf 0xf21dc2b837) (leaf 0x158880))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x106e06262)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdcdb224a)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x132e5e27c)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc758730c)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1388c0)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf1ddc3b6)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x1546a1540)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xbb56f238)) (leaf 0x1fa1f43a83d)) (.fork (.fork (leaf 0x107145) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe6dc638a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x14267d284)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xd3da0246)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x128e4a492)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfb5ef25c)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x16fed829e)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 12 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 6 5 (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 18 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 3 2 (by decide))⟩,(up h 62 [58, 30, 126] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 10 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb5d642c6)) (leaf 0xfe1f43d85b)) (.fork (.fork (leaf 0x18210418821) (leaf 0x1338b6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe0dba372)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xce595242)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf6de625a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x161ebc296)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc0d7a2f2)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1368bc)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xecdd2254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14be9028a)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd85a9350)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12d6534a4)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1308b0)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x17def42a6)) (leaf 0x15a29446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 1 5 (by decide))⟩,(up h 61 [62, 63, 45] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 8 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 4 6 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 11 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb355f2bc)) (.fork (leaf 0x1f21e43a869) (leaf 0x2bd))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdedb636a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x10915d) (leaf 0x134e624c2)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xcad8e240)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11fe38270)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xf4de2258)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15aeae55a)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xbdd742e6)) (leaf 0xfe1dc3785f)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe95cb252)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x144858)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd5da4346)) (leaf 0x11519b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13c8c8)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x12f8ae)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x176ee62a2)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 7 5 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 3 7 (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb85692d0)) (leaf 0x1f61fc3d83b)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe45c124e)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x13de744e6)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd1d9c244)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf8dea3d2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x168eca29a)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xc3d8023c)) (leaf 0x18e23c44887)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1378be)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xefdd8256)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x150e9a28c)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12589a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13065927a)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1318b2)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x184f022aa)) (leaf 0x1822e4588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 2 3 (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 9 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 5 5 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 18 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [84, 88, 92, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb155b2b4)) (.fork (leaf 0xf21dc3a869) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1328b4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12681c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x133e604be)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x120890)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e635270)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf3de0258)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x107169) (leaf 0x1576a7290)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbc571238)) (leaf 0xfe1ec3b85f)) (.fork (.fork (leaf 0x19214424809) (leaf 0x1358ba)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xe7dc838e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x144e82286)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd4da2342)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129e4c496)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xfc5f125c)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x1736df2a0)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 5 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 3 4 (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 42 4 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 10 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 21 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x11b886)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10ce12266)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xe25bd24e)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13ae6e280)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x122894)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xea15429845) (leaf 0x124e42274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xf7de83ce)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x1656c3298)) (leaf 0x16e25c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xc1d7c23c)) (leaf 0x18a25442883)) (.fork (.fork (leaf 0xda1742684b) (leaf 0x117e2826c)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xee5d5254)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1468dc)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd95ab354)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13d8ca)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x102dfe260)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1816fb2a8)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 39 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 5 1 (by decide))⟩,(up h 66 [65, 74, 98] (by decide))⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 17 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 11 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb4561234)) (leaf 0x3e0400790ec1d02c038)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x10a60d264)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdfdb836e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x136e6627e)) (leaf 0x2023e46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x121892)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12163b272)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf5de4258)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15e6b5294)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xbed7623a)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114e2226a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xeb5cf252)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14968b288)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd75a7248)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12c6514a0)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xff5f725e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x17a6ed2a4)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 1 2 (by decide))⟩,(low h 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 4 2 (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 11 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xba56d2d8)) (leaf 0x1fa1f43d875)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x134838)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe5dc4250)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x142854)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd2d9e244)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x127e48276)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12e8ac)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x16c6d129c)) (leaf 0x7a0ec1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc4d82302)) (leaf 0x15224444885)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b62f26e)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xf0dda3b2)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x15369f53c)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xdbdb024a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13165b27a)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x105e04262)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x188f0a612)) (leaf 0x2023e4608b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(prev h 2 7 (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 9 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 34 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 5 7 (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 18 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 46 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 12 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [92, 96, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24e46c78d8911da235446b88c3116e02e44564d899b0a360c6ba8d79185a35f46b9894d1b1e253c49a8d8d1242241c6c48873110a362c44a88a51171363e49d89390f6623726c6c93b1272243c3db89109b1735d46bc8c2d1ae624ec49c8907121223d447b88e911a636244398885112a229445a88ad115e03ac26c875e9b1323dc47a893b127221ac43680ed09b61d7a6c1cd851b0624da6c2c9291a9624aa6c1cd831afa36044928927121e24446c288b711ae309c4838d8791ea1ed447b4c27984e23b26c2c911121e22b43d588ae9b0335f46c088bc9afb35f46b988a69afb35f461688969afb35e46be88869b0735d46c14d799aea35e443a4d759aea35dc4304d759aea35fc6b8884b109a21044218833103e20643c5881a9b07360c6bc8d7d1b0235cc616890d184e23b448588f711ea21d44438897114e22f446b88b7117222b445788a5112a2214439886b10da03c426e875e984f36046ba8d771af235f46168d7319a6309c6bd88bb1096235443088ef10ea234444388b7112e229a6c0cd811ae622a26c0cd81185a22626c0cd7d1b0222226becd791afa21e26bccd791aee218a6bccd751af221426bacd7f1aea20d26bfc82d1a8a20ba6bdcd7b11b9360e6c18d73185a36046be8d771af223c447988dd19a6235461388bb11522264444887910c6213c6bdc8410f2a210a613c8dd115a1e9c4574cd391ba230c3d688c49b07360c6be8d811ae630b46bb8d7511b2236c46188c519a6218c43c8889113222a445d88bd115a229c44b888710ea21846138835109602ec4204c27905a309c4174cd39af235d44278851108620d4669882e9b07360c6b98c2d1b0235f46bb8d791aea35c445f88c1115a22a444c888910ee21e44358863109e21444208837003e206440f4d7d9aee35f44324d7790b2351c42d4d839ae6360c4554d73913a354444f4d83985a360c44d4c2d911a35244474d839b02360c4454d819b0235f443d887d10d6219442c8c2d10b5360e6c18d8110fd360e6c18d7310d1360e6c18d7710ad360e6c18d7b107d360e6c18d7f1055360e60c8c17102d36066b98d7d10cd35ce6bb8d7310a935de6bd8d77107935ee6bf8d7b105135fe60b8c15102935f66b98d7910a535ce6bb8d73107535de6bd8d77104d35ee60a8c13102535e66b98d75107135ce6bb8d73104935de6098c11102135d66b98d71104535ce6088c0f101d35c66078c0d101935b66b68bd89adf2f5c6b6c77317a935866b08aa69ad735845524d699ac22a8a6b3cd61154135966b08a9e9ac72a746b0c7691535357e00487df0015357600487dd0015356e00487db0015356600287d9000d355e00287d7000d355600287d5000d354e00487b90015354600287a5000d353e00087a100053536000879f0005352e000879d00053526000879b0005351e00087970005351600087910005350e3ba876b0f0935063b987690f0534fe3b587750f0134f63b487730efd34ee36d800a9a731b640054d378dae002a69ac6d5001534ce35f800a9a631af40054d2f8d76002a696c6b9001534ae00586b5001134a600586b30011349e00586b10011349600586af0011348e00586ad0011348633e80069a3f19ec0034d1d8cf2001a68dc677000d346633a80069a2f193c0034d158c9a001a689c64b000d344632480069a1f19140034d0d8c86001a685c641000d3426003863f0009341e003863d00093416003863b0009340e0038639000934060038637000933fe0038635000933f6310800299f7187c0014cf98c3a000a67bc61b000533d630c800299e715bc0014cf18a0a002a677c503001533b6280800a99d713fc0054ce989fa002a673c4e900053396255800699c712a40034ce1894e001a66fc4a5000d337600184a30001336e248800299b3123c0014cd7891a000a66ac4770005334e23a800299a30e7c0044ccf873a0022666c39b0011332e1cc800899930e5c0044cc7872a0022662c3930011330e1b9800899830dc40044cbf86de002265ec36d001132ee1b5800899730da40044cb786ce002265ac363001132ce1b0800899630d7c0044caf86ba0022656c35b001132ae0048359001532a600483570015329e00483550015329617c800499470bdc0024ca185ea001264fc2f300093276178800499370bbc0024c9985da001264bc2eb00093256174800499270b9c0024c91857e0012647c2bd0009323615d800499170ae40024c89856e0012643c2b500093216159800499070abc0024c81855a001263fc2ab000931f6154800498f70a9c0024c79854a001263bc0050546001a63ac0050542001a639c005053e001a638c005053a001a637c0050536001a636c0050532001a635c285000131a6141800098cf05d40004c6582e60002631c12500113186091800898bf04840044c5d823e002262dc11d0011316608d800898af04640044c5581fe0002629c0fd000131460448004989f021c0024c4d810a0012625c083000931260408004988f01fc0024c4580fa0012621c07b0009310603c8004987f01d40004c3d80e6000261dc00100e2000a61cc00100de000a61bc00100da000a61ac00100d6000a619c05d000130c602d8000985f01640004c2d80ae0002615c055000130a601c8000984f00dc0004c25806a0002611c033000130860188000983f00bc0004c1d805a) (q (ReplayFast.packedGroup 6 0x3d5c3bb8e4517b93d5e5ed870917b93d560c281a69ea73504733837907c93d467338e049e9f2aa42f18aaa9e9b2aec55e85fd0be21df27a5c029002200343bd4f49815602b43bd4ea79d4e15d43b34f47980630127a2cbe31c2a2f927a1c77705b6106a7a0c1e50ec93cfe6278d3c9e7b116c22b81769e7702841584f3992e6148c4ba4f37870e0e2c3bb86d30ed93cd63b7861710021852799c4710eb93cc66bb8d909e5f1ddc16d841e9e5b2aa42f58aaa9e572aec55e824904961dea794c1851b6d3c9e64481c69e4b185c3b74f239d7a027c3ae4f21996e350278fc3f307da1d2278ec62d0d413c6e3b7827d0f1a0a0278cc3ad075e38342b24f179d52139278ac319063a34f2789c1a90ec53c4608a8f0f9df6392c76fcedf015e0352786c763011e3802785c0dd01c234f2784c6290d861c0a783c76503c2313c0f24f05827e04e46a04edf9da6034c3d18ede9e071dbc1e48e67196209e2780c40308353bfe3b1818503513bf610585bb0ec93bee053808d01b53be63b3820104553bde2f685f51d6d3bd632c86631a7d3bce3ab86e50e853bc617d831906a136e60738e5b1a7934463b886a31a221a82641c76d0eba17a46418db91b5e091c1e283fa98571dbc13c8c2b05013bbe09d813d0ef53bb60a9815706c93bae13c876e9dd30b6c3bb4ee782963502772c4e70ebd3b8e1698d3c9dc3023476fc0991a793b7621b87789db70d3c3b84ed984f61dba626c2db0ee1310e3ae8c43189a009276bc0f90ebd3b5663c8ec69da703543c480d89da3107c3f0841a9d9f106c3bb4ecd988a31040e34ecb83c61d92764c6ef0ec13b1e3b7823f04f13b1611a82789d871de410084031bfd3b0632d86511a7d3afe3af84e50fca138a75ec0f50ebd3aee10087789d731d9c0bd822e99b31d943af84cb09c633642d74eb7898a132c3be4eb583fe08ba70ec5191c393ace67386810ef93ac624984950ef93abe3b0849f1d5b1bbc2b24eab8c5a18c41f14ea989f213d41164ea7830615d41144ea58eba12642f084709d4707fc1164ea18dfa1bdc6a14e9f85160f8a74ec1290266399a74dc7710c461a043534e998ce63a5e171876c9d2b1d743c680270eb93a4e3af84f509bd3a167428b509d233a145a74e839d062e9a747ce8516a53a367428b549d173a0c5d44e898ebe3a1e26684e29d0b2d2c6ab8b4c9d072e8c6ae8ba49d0308040e14e378a9238da73ac2011ce9391e7238b689cff391c5b34e7d9c8e2daa73dce4716d939e65bc832516f539de5e183bf178939d620181c2995b0f8c1f38cad1ccd39ce3848e7183461d8a737c75f09be138c6878cdf1a7d39b627c84ef01b539ae1f58e671cd3356c1b24e67876e0ecc6a04e658b661d92731c7610aca15b469b8e369cc31d8c1f681a29cbf095c3b64e5d8ef2117c71f83b71a81396e26780e90ec939663af84ef09c5395e1f587bd07cd395612a876c9ca7189c3504e518ec215942b68d370dda350a727c76d04a61f2c12b4e4d85a20b1c69e4e4b859a0b1469e4e499a8e004c02f4e4796c635645b24e4587e61d8a721c201046139063b38115045138fe22f8cc908c538f61d682789c771bbc3a14e398d0634fa71bc5411a8538d66208e2b19020d22719ccbf1a8138c624c86129c5f198432b8d3e9c5b0114242875c9c5736641a48c8d192634f2714c6f107621dba713ccc7199a0fa2712c10f09e21d7a711c34f0fa23662710c3e90fa60f9270fcd171a7d38762908d429c371b143648d429c33150c2a68d429c2f18c414b87709c2b10343bc4e1386261a84313876e9c23024c0d14e0f86160c243af8e0d893e1dba705c041012e034a704c50f0a12350a703c42b0ef1381623287789c0735746a04e01834e1d8a6ffc4630ef137f63b3817d045d37ee6058c1a9a9f353c5924df99a9e2c8a6fbcd4f164137d66a78b1e9be7353c58e4d9b9b36278a6f8cd9b13c137be6cd89de9bdb366c4ee4deb9b36276a6f4cd9b13b1360e6c189709b1336244ae4de79b12256a6f2cd8912b1378e6c489569bc336244aa4d859b0a24d26efcd85126537766c289309bb736144974dd99b0a24b26c0cd811245375e6c089209afb35f44824dd59afa240a6bccd79119d374e6bc88cc9b2f365c4594dd19b2e22c26b9cd731145373e6b988a0985b30b44494dcd985a22426bacd75110536466c888709b9736444374d779aee217a6e4cd7710b935fe6bf88329b8f35fc4184d719ae220826e2cd71103d370e606880a9b831dd43974dbf8eea1c326dec7750b0936ee3b984389b731da41224db783561d8a6dac02b0eb936ce31687709b63145c28f8d429b5f1dcc3bb870907f136b63b381f1045936ae0578093059203626d4c6eb070e14ec6d3c51d0a4e350a6d2c76d0c5618cc3b78da3846a09426d0c709034d367e1da83b91a8136763b18093034d353e58c8d4f1635366e4ea8d4d13ad36661a58770984f27d40c889f69b0335f44848d81184d364e6aa8d3e9afb35e46be8d929b0335f46c088d69af3365c6bc88b49afb35e46be88b89b2f22b44578d95812a1d7c25b809b0eb9364e46988e911d6334c4664d799af235cc4524d799af230b444a4d799aea35e44424d759b2235d44394d9190d621b46c5cd8b0ebe12843b04d8b80d21d7424e87609b0736246c1895e9b1325446a989529b07360c6c08d7d129a) (ReplayFast.packedGroup 6 0x27e27dfcdcd13f9366e4e98d9a9be327446f84fc1939e37c26f7c9cd1bdd3e964e58dee9bdb27246f64deb938e37b27d1cfa31bd53d9e4e18dea9b9b37347b34fa3938a37366e689a69d0726ac6e6cdcd13193a2e4c88dcd9b9a25da7afc97b1b9b37344b24f9f9b9a25a26f3c9471bcd378e4a28de69bcb250c6f24f5d9eba378a6f0c93f1bc537366e68de09ebb37344a04ddf923e377a7cec91d1bbd377648d8ddc9bb724646ee4f579eae376a6ecc9151bb537366e68dd89eaf245c6e6cdcd11f135ee6e688fc9af335e46bd4dd39ba635ea6e6cdcd11bd3e564718dcd9b9a231a798cdcd119535fe6bf8f309fb33f647984dfb980e37ea7a2cc091bf5371e4038dc69f2720246e34d6d9ada3e4a6b7cd6f1e8935b66b68f949adf35bc7ab4fa19f423e727b0cf611eb93e867d08f9e9ec33d847af4fa19f423a2a7b0cf611d053e865cc8fa09ec32e5c7b04fa79f4e3e8a7d4cfa91f493d8e7b18fc09f873f0c7df4fa79f4e39ea7d4cfa91cf93d8e7b18e469f873f0c73f4fa79f4e2d827d4cfa916bd3d8e7b18b5c9f873f0c5ad4fa79f4e3a327d4cfa91d1d3d8e7b18e849f873f0c7484fa7967a3e9a7d4cb3b1f513d8e59c8f629f872cdc7e14d639512358a7d7cfaf1f313ec67d88faa9f673ecc7d64fcb9f963f1a7e6cfcd1ec93f167e28a511f913f3e5148fce9b37366c7cd4df19be23eea6f7cdef1f7937b66f68fd49bd737ac7eb4f679ece27046f44de1927a37826ecc9131bb135d66ba8d969b9b37346e84d759aea35ca6e6cdcd1b9d35d66ba8c2c9b9b37344408dcb108a37226e3cdc71b86207276ecedd1eb541ee16c90799f021db279ec2d31fda0b2469e81890826071a6d4c6df1b513e160da8f849e070f4c7814e138616384a715ce2b0ee13fee1d68ffa9fdf12247f74f3b9aaa3cea791c49f1e453dde0f48f769a9b353479e50779eaa1d8a776cd5b1dd93bc67788770a0eb166c3b34e359c6a1dc26d2c62d1b4941ce6ca84b8a0e33cdc1c64c8388321dda658ccb119053b4676887769d2b3a546da4e3f9c7e1de2837cd510115351e6a3805ea0db357c1d0506b83ce1d92834c1e10ec9419e0ef8764a0cb117c3bc50638b6e1d92830cd4d0ae1417e2b58760a0bb159c3b0505b8ad21d8282cc5db0ecd415e2d78764a0ab16c43b2505384fe1dba828c4190eed413e272875ea09b00943ae504b8e4e1dda824c5b50ec9411e270875ea08b1a9c3b850438d461dc2820c6a90ee140fe3528770a07b354c283503b9aba1b0281cc6090ed940de6a284789a97352c08050359aae0b02819c4610ef140c62338778a05f18343b6502d9ab61ada815c1a50ec535266a48076a05308ac3b35027845e1d9a812c41d0eed408e2108776a04308a43b3501f845a1d9a80ec3510ee1406e2b68760a033138c3af501789be1d7a80ac4730eb9404e07b875ea02309f43b7500f86921dc2806cd550561402e140876ea0131a843b8500780521d72802c0230eb9400e305876ca003181c3b64fff8c0a1db27feccaf1a813fee184844a9ff3184c3b74ff7812e3fd602180d29fe718b43814ff18d961b1c6a14fef9c5a120c77d875c9fdb029c0578d3c9fd735543234da38eda0b7c14580431b453fa610087789fcf324c64d8f1a9fcb1ddc3bc84031c0a0f3c2104fe384021de27f0c7771fbf100c7c14fdd8e121d443a14fdb8eaa1d0a6bfcd7f10913f666bf88469ecf3d9c4f44fd79ece27aa7eacf6713d93f4e51f8a429fa328fc5224fcf947e29027e6ca6714d53f2e5338a6c9f93299c5344f659eca29ea7e3cf6514f93f167b28a789ec73d8c5a24fc39ec62d0a7e0cb6f16e53efe5b78b709ec33d845cf4f5f9ebe2eba7aecf5d176d3d5e7ab8bde9e8b3d145f34f599eb22fda7decf6713dd3eee7b389f09f7328fc5234fb7947e29227daca3f14953ece5338a6e9f63299c5384faf94ce29ca7d6cf6514fd3eae7b28a809f533d8c5a34fa79ec62d227d2cb6f16e93e8e5b78b769f433d845d04f9f9ebe2ec27cecf5d17713e6e7b389f29f333d945414f979eb22fe26c4cd8912dd3e567ab8be09f273d145f44d839b0626227c8c54f0a8a350a7c7c127025e35027c6c28d06a53e2e6488c8701b13e261e083c31a813e1e649832d1a793e163b280af03763c2c0f14f83883e1dda7c0c66905ba1dc27bfc7631b3a024c0d880d89efb10643bb4f238ebe362c24d8f229ef7365409b81a29ef3027469e4f7783fa08ba7bac771022a0d227b9c4cd1cc93dc63b0850d092e36127b7ce6118b638027b6cc491a793dae26384cd1a7d3da6763875c9baf14447384d81869a1dc26e2c25904c21dea6c7c10f09f21d7a634cc690ef536162b287609aef1d842a0856a9b2313d427c82289ae3039469e4d7b9af623926c1cd831b1336246b88d791b2e35cc6168d751b2235dc6bf8847108236144a489391ba602fc4614d719ae235f46c289491b1e23926b8cd851296377c4a48d8d123935ee6bd8cd31ba6239a6bdcd7b1afe211c6bb8d911aea30b46b98d9719a623226bfcd7f1ae2370c40488071b8a20643c3881a9b0b36146c08dd511ee23d46eb890f0f6a24427b3c76113ce15ec4f24f658ef229dc1088a749ec72cfc6aa8b409ec32e6c6ad8b9c9ebf2eb479b8baa9ebb2ecc6af8bb49eb32fcc5fa8f591eb71cb43b24f5997ea3b745f94f5797b6))) (q (ReplayFast.packedGroup 6 0x442e3b0910b222944666dc9068a22b1d8c8888767203e04543b887490e861bcc71d876f0222045c3bb90270af605ec88a903f20120a4468c87790ebe1d8c3bb87f90b2e412c68a8e151bfe0cb419590f12032444c87087651aaa06146dc8ecaa1e31dbc6c584971dd640443ae823f21d243c2889c75f0ec6405c80c8d950b523dac80d8d550a2234f40c48db6a22b1dbc33291150eda348488951178ff2412a88ac76f0ebe194c32e866521c21db4889cebf20320a2c3ae8d8b1d8944463b381071b59443e146876ea21b1b7c3758d42a2171d9c1008778a2130ca46a5510795de098c576510585a24332881c5e91ffd440682b903d0a363ada87fc4af096a34fa878d0f11a7943d63b790e921ea1f1c76c50fd95962b8457e8fbb1662422c7eb8b8f1f862cbc7cd8af715f22bbc5768add04c62b1469e8abd049a2aea672cd1b19c943ee5bc8b7b06360c7c69e50f98bc23fe287bce2d108543d63b790111dd608cc87450f39a7a3fb4878c189038d43be329865d1ed543b60c5818520ad43ae0c581851cc943a605680ab1b8a3fb27c4cbc51f122f0a873c7710cca3c72872c0d90f26036a871cf6b1d7d43867b587651a7e06142648ecaa1bf13442648d3ea1bb00f43bd50db9bd627fa86ccaa9046e2aaa86bc45d07cd435604b875ca1a7346c69f50d18afa1d82867c5530aa2350a866c2332019432e3af8497219312c480b4d799f3a35e448750c7934a3e444d150c5819a39c26cfcbc51b3e2f0a6bccf9d1af2244485180ef11e9430e4ba814112e5430605b80b51a793b9e0a38ee6a17f32f46a04f7ba02e3dec6c250b38186071a85cd05f1aee42e2846c8f701c623d2660c1c71982072a762cec50edd387e62b8ee699cb339470f4fbf8ec21b842a4905a98bf317c7194dcb86ea0df46a04c839e6e320a756c49b1d593d762a090489aff3d7c6bf8ddb1bca25ac7ae8de113263eac6f58dcb1bc625b44c089991b12377c4c3899b1b9226d47e0907f1f7e26c47d28a09140a423450f8a1b142e3e647db8fb91aea3eb47488e851f9a420c6b28d691ace2adc55a8ab3159a2b245628ae515c22b747de8afd15f242ca85ec44d08a6071a85dcc230ef542e62a48d42a16f2bbc3078aeca16b2b3c565908715ca2b8457d8af721673eec858cf9b16622cbc8458fc3171e3f5a857c0470eb942b62038f82a1570b843368776a1530a543b64df39be62caa7b2cf6515e9429e56c8af4a14b2b645784fd1955e2b026b1caaf158d3a3e7478d629f8b3f146b14e7b9cf63f426baca131fa13f3e5098fce9f473e8c4fd4f679ece27ea846cfa314013a2e74589a89f3f263c4d44fab931e26ba6e6c96712f137864b3897e9eaf3d5c6f04dd99bb237827b2cf651f8f3f1c6e68fab1d1f3a3c73ece7d1cf739ec7dfcfbf1f473e8c741ce831d173a2c7afcf5f1f3e3d767ae8f579af63d5a7bbcf770ecd35fe6bf908c9fb33f646ba4dd39fb2374a6bccfd91af13e767ec8f9ca1473f648464f659fb23d927e3cfd91f8d37367ec8dcc9f573f647d54e8f9fb23a3a73ecfd91cf939ee7ec8e7a9f7f3f647df4fa39fb23e8a741cfd91d053a2e7ec8e8a9ebf3f647af4f9f9fb23e7a7aecfd91eb93d5e7ec8f569e633f647984f959fb23e526bdcfd91af542862e0870ea13f1a34345509d8d1a135a84dc6ff0aad42661998316a12f0ccc0295095878a0e3a849c3c502e142461e2814ea11f1cc42c34d7d887608526bccd791af93e766bc8f9ca11b35e447f4dd39ba64232798cf3111f53e567ca88fa9aeb35d447d508d9aea24026bdcd751af53e5e7cb8bfe9ae73e5c5fe4d6d979635b26f4cbc91bd13e867d08bc09faf3f5c5e04fa79f4e35ca7eacfd51ae5422e7d38b84a1133f545c24d4f9602353a7decb011f79421e57f8fbca10b2b4c574508395a22ba27d7cad315d535866b08ab89f5b3eb455c4fb59f6a3eba746ce8d1f5d3e667da8f98a1033a347cc507f941a288a83eca0b14453d6e5068a249b87282c5124d9b9372366a6e4c9bb1b35360e6c189a09bbf360c4cf4d7d9afa377a6eacdd51bbd3e766be8f9c9b9737547ce4f319e6223826bacd7511c13e566ba8f94985b30046024dc79032371a6e7c81b1b8d3e4e40c8f929b2f206c7c94f619ec22efa7d4cfa91b2d35ce7d48b869f873ea45c04f639ec63f0a6e8cf6316f9365e7b18b829f873f0c5bf4d759aea23226bccd751af13cc66ba8f309f2f2fc47cb4f5997de3d626b6cbd31ad937a65e88d6c9adf2f3c6b74fa1972a3e827ebcb931f413e9e59a8fa69fab2ccc7d34d4f962e353a7decb151a9d37e65898df89f772c446fc4df7961e37da7cdcb0d1bed37d65858df49f932c246fa4df3960e37ca7b2cf6515b53f1e7e38ac29ecb3f1c55f4dcd9b9a2ac27e3cdcd1559358654c8d609f5b2a5c6b04d6b952a35aa6b2ca931ad535a65488d689acf2a3c6b34fab9f5635926b1ca8b1ac937366e68d629f5737345464faf94ca3eba7ccca631f5d3ec65308fb09d23297c7d84fb394ba3eca742ca5b1f653f2e52c8fca9f9b295c7e54e8f9d1e3f327e2ca531f9937366e68fc49d1f373452a4fb5947a3ed2746ca3b1f693ede51c8fb69cff28dc7db4fb9946a3ee2723ca331f713f465188fd09fa728bc7e84e7d9cfa3f4a7e7ca2b1fa537366e68fce9cfb28b46e6cdcd142139ee50a8dcd9b9a) (q (ReplayFast.packedGroup 6 0x1d7a6d1c767204e060c3af876d07063dc43ae87631b4638347bd517f8ebe1db416f81170dde1b94379876f070645b4145875d07c60fac28684971d7e060c10e901b202e12d43b1877922fe100c211517f87e20fbc78f8e670b521d94893816320d145f666590e91a82061c0e350f3865a0cac879517b86f645e61ff8ece9d3f0e0c74f516f8ebe12648b7508b959e2b9457d8fbb1f7a2cc484590b51fae2acc5c78d671f863f345978fd31f36285c57b89ff15c237ac56489ad157a2aec2fd90c6a2ef441c8a280a51a793866375910d1c3214f43be51759e6e1b447be51739652385c5935171a2c61de28b7d0ff202d38d671a80d4a2db1db41c18da2a25b0c1c896516b957a1f2455d51699552090c55551678fa23b6a8b2cf6b208d4356716848321aa034a8b1c76722c3080480f515f83fa407a8aec9f5031627da8adc8f7099e23d286dcfcd135a436c7e9515992ea442c4b9515793ea062c4fb50dba1b6285a641c53b0e46320a8aacb7916f6454e196832b1a7944f67389051226a44f28a8c8c3016223128a6c8dd1ba64534461514f95de1f3c576514d91ba374c05888c4a2973e4c2358dc6a2931d8c0968e70a1f31dbc24d90f8a28f2aa42f48aaaa28b2bbc576826904ba1dea894c04d2251450e20381c6a28325d46d38972a27f3fdc3b64c7f8ece041c63f901ea27b3cdc899513b9f9a2cbc6b38f9b15662be45628adca2733c2c64c51378316412289ac5110ec144ce3fa853a98d317747fc4e4f9c063e4263fcfe90ecd32de65b8ccd1a813e1e75e87b501f5426679b853a99333b5c3cc90129a8b34f474cc18f1c0143de16f876ca203120c716876d22530b7c069512f86060c3c69e4f459e8a1d8a86ec04b21b93d167a2912f22514486577826715d93d163b38f45020e045c3bb912122021d9c7a281150ee2041c3af81110206045c87b877722421c14384912f0ef21d848138dd71d66060c0bd8eaf20be42e46c28e731b423dc43b7854b0a7e357462d875d026a399c6a09033074a41b41328c6b1d321dec804903f1a8a33e43438eb0a2031d940c287611d6636827a2d12f203d35e67f680d8a1ef1ddc2cb898b0eee448438487670ec2375c4b18d89225e1b9480f8117127643dc6bc8de312da261c4cd91111d6636847398c5b022a2e243b88ddf121e1d7c3798bbb0dde2c143b78bcd0e72283c383870517d63d1454388dd17f6289c0c2818b137a1d94526911d13ee372426790ef1ed641f43bc8f4711ea2d64804903f1a2e344c3408683210239dc6b990a3052234544628abd16f2409c6ff90331bd2376c5938fd9030606dc1df8e671bca37644b98135196a25ac6f08dcd13021d74554899313323eac24b8fad136626dc6f5901b1cc637c47d28a0513fe152c29f86c5207614945038a211436285c4d18eb71cfe391c7e98f9f0c5e3a447428fcd1ece2b5c6b28d691ace3f3c8418ab7156a2acc7e28acd15922b947de90b099df33ac6779100a227146c2928d42a2431d0c3b3912f22421de43b086ef0de6407c8888117022a040c08890271d66444c3b281851d96326484c511382f6060c3b88eb30ede1d243bb8e99222e40fc70a8d151c0a37fc1e7832d06561d7c84c9113030e062424b8e671f0e1d7409a824118fe39a274cc75f0ede3a64332913121de1db43ae9019051608d40218d8b200e414c72780d7184630c463451318ebe43bc75f4e819fda3a026d7cfed038e102c69e50999b6e38046598c7f2131449e2689126a1330c5484c8daea25f1d9c1008778a24b04c4096875d092e449475f512d85f634f2895ca031435426684c83fca1f31dbc31390f89e1b0624786510b9b4e357c77350f7a1ee2102858cd6315c62bf47dd8fd115be2be48585117a22e1dda890d12122161d9c0be9026a2531d9c0be9026a24f36e42648d571a7d3396098812d19ca3612892c5a920b9448e37786f30ede0a4472b51219fd21d9a88fc3891d3d3f6e2f38fea984b013472680d29a930a3c0248d489dd7018c032877aa2171d848858eeb184a3f6a6ebc50d21aa375a612c7670eee1d8c38486e50af2407c8888117022a1d7c75990e71bae1db46c28f711d5e409c6c5875d07c20f6c7624fdb9dd6442c3b087671fb6407a72acd8b1b093f6e37281151fb61dc2775cfe90ecd33660598d3ca22b0e946a0510b8eee442c3b187670ec24454888901f022e1d7c08a87711d6636840c28765031239cc62d87091bae2e2408881030e0a2f345f58f45150e2fec38c9009207e1de47a38e771ae6409c6f4857b02f63abc3b7829119b23dc46c290b920be1d746c58d5d0a9604d47338d4120660e94836825f065a3b1c69e4cd98ebe1c243b18eb31bae15ec757876f052226f43bc8da1030a1d940c58e7318b61c1c379873919b244747b585a30d06406c8198d8b1cce32d4775511da23a4062759c75f1b2a025c80b8ce5892e1d7266cca4d0dde1dbc1488b270de62eec58287390ef21c645ac87110ff21d7c49d890f141e1d8c3838705131623748248cd91cca152c29f855d0abe38dc7b584cf19ca268c4b190171aba1a0c68988f5118a36545bc90331bfe2af47398da1079e0eec1df83b3036e316c81d8d4112e614ac2928cb5026a210c7598aa9185618bc3bd876d15ae00f46bf8e55184a371a88ec55f20ad446e71b8581209144563b382010ef1) (ReplayFast.packedGroup 6 0x451c8a651c5a38a471c85850b5a38a471c85a508ba38e471484550fda38e471487e51c3a386471c8a391c51afd3ea68e38fa89ec7471c7b14fc7a386451c7e34e7da386451c73e4e83a28e470c7414f5fa386451c7af4ddf9bbe366a6e4cddf1b913f668a38fd89ba7451c6e94f31a28e3cc27cad1471f2935ee8a38d7a9bc3470c6f04f57a28e3d5a7cecf9d1bc5428e8a390a29ecb470c8a38f649fab471c7ea4e7ba386451c73d4fa7a38e3e9a7d0d1c51f4137368e18dcc9faf47147eb4f61a38a3d82844d1c721113f0e8e38fc29ba3471c6e84e8ba28e470c7454e8fa28e470c7474fa3a28e470c7d151e9a38625aa8f3d1c312d936266c48986a3cb36244c251e38bce3daa85fc2e120f13c2e3af8f0b19321dbc37790f89ca7394c3b850d38e120fcc3bb4d11a0123444821865d21a5332666490bea3c31fa486a4f4b8eba0a2413982751e95477e1c18f7ca3bb166c2ce8f83012636740dc80d8a3b70ebc8ecc18320bd427e3b685e1213d475e3af8f6b209d47560f880932025474e0be828d1b0d47462a3853f0ef9473e213844aa2071db424191029c6733347194eb78eca41543fd9056a0c3418475b51cd8bca40b28e5c3b706f20fa28e4c4251a813fae2ee8fea9bab453c8524d87870a0f8a6c1c1f30ec5363639587469bcf3e746f38de31b1a376a6efcd891bbe262c6c189730f7625d27ced1471f3a24444878d871ba9453e581914f1609471e5ab91c70eda2d648e490ab0ee147265ab907b16b1471e5ab8f8116b147165de8e29177536266c491c392c244d44b151479086451c3b6848b1081451e421804f1081360e4c28d829bab428c6ea50d9a1b2451c3b651c185be3b3a675c6df221a382467551bf85a60fc47f0518b8a1a14ea7aec4831e6532fe3e69022a37b06248de517da2fa43a465f81c2a183230c86088c4a33346642cd8dad04021de2875c12b035943de554823b155544de11c8e69826a39a263fcccb1a8146d670e910b039146ce1498295201146668cc81f1236646d463f91371dba1cec7a2821f1dba3f9289bc7771b5607c489b8f0d225d44de8cc817d0ec207c41d8818102f6060c3779137221a43dc3bb8dd701263fa488885c50b1e38048758f8700ce1d74880853b0a4e34cc3bc8fe1080639d417282df05a6408c87490390eda0f742f4900aa26f1d840f88093226e44442e28e01031606147ae8764a26f38640fe87650a8244dc7004c7f8b3a3aec6d651b5a33246d463f51b9a26a36da63fc77703e23c7c63f83ef07e21ddc2c785d1043e3b748dc876d0ef2464c8c58403237b029c0e3518b8eee1de48c58ec323773c548c751b98eee0e0c16f8ecf08061de28dbc1630ec946d60f8859d18fd46ce764876ea1ef1ddc79b86c721ee4142675cceb20353d467a88778a3633e7c7b351af988e071a8d6c75d235708d48025015a02a338479951a987060a4c1f151a788b23b3a8d2cd531a85468e6a98e66a33f467c3b251a18eee3e2c1648ecea33f38dc824519d8dd6398c285910ca337362c808519983e23fa41184e1984221de281bc28d0eda19943b84cf1a1ca036c3b68e2d0c5a3ffa84fc4831ffd465e11b876c9c27384c3b650bb825643c60c3902a99cf1d8482e87f320b546262cb8776a2ff1d8482f905b0a22362c80251718ab638dc2a3853f0a7614943be4f458ece3d140be87671fc6409a892d1250ebd3d163b18f4518fe45c48bf876123121d9c3a181171d66409c0c18e0d0eba39147008e71026a464a8c4cfe30ecd44561f283e706ea44528c7c7712086200c81f517f8ec61d9c8b8811518fe1d7c3b8811722fe463c401903f0c5e18943b086e51c2e3d148c4902703063ae4377876f0dd61bcc36f811102063acc3bc8ce71b16125c2af856321e2387485d8765232e427c26e8eb70b7a41841df903307d646543418f371c023dac899818b0c06412439c8feaa1771d743bc876f1a2e461c7388e01026a063c7338e0520660fac1ff840106560cbc79b84131a8234f4899823f1c5a414c80380d704ca42ea8c3c77907de399c8ca4d17831a31e28cbc4970eba362c3bc8765232e427c75885bf0d0e418c819818b1c0236dc1f7812b1ccd427e3ae847d0a763cdc7f883eb1aa6160481e8e6708da090409a904ca32f1d943bc85bd20c2418c1df818b232a38026c9c779080638147f283ef2326399c63cc12b1b6d43c63bc8ec308060cb41958e0521e643c41e78c7907e2108a673c77918fe1d9c8b881150ee21d8408b8eb322fe463c401903f0c5e189437586df1e8a462481381832032461468d8ce71b2638748cb855d213e345c3418d131a2a40cc1df91871fe21fac3638cf1206e386284fd01919b6339c68d91850ef21d7c69f8e6f1aaa1d242d487651b821cd484e909f09aa1a241968db8a32f406c2888dd71b6e0fbc8c951959c0a103c1f551938ef2100c0c38f509b271de476184030d06364c87951918dd61b7c6d88eb10a361494886518f8ece45c408b81150ee245fc80486651e8a0b948c490270ef2100c8c6ce05079e3b3a8c5c7791fca3b0c20183f121e546263b382010ef1461e36f86eb1c3a44cc80d847d0c0240ec70c5185a02e337c80c51838ebe125c75f90171a3643fa8c0cd511d81368e80b901919be346c760517f98fe1d9c8b881171e8a1d848bf87431c8a3f8c6d14e0d9ee2)))) (q (q (ReplayFast.packedGroup 6 0x287c6e4907f2146376c6f291e912fa264c4d68deb140a286c7db8fb51f5a27fc50b8fb91f62359455b9085210e1d7473a8fd91bb237347cf8f67247a35d473e8fb31f9635a46b38ab515662b3c5658ae515c22bec57b8fbb1f362cc45978fa71fae2e3c7d48b2d1f922bcc56e8d631f8a29342198d92a47b1d746e780191b2d39d646180a91189446691887790e42446479b84031d9d446637986ef24621d8c2e98cfb22221d7c36f86eb204e060c88c901b092e1d746fe8d330ef21c847598eb9246a39d43f4848b01ae060491e876ea23333ec2e992310dde1b7c37586f30ec644446998eb3204e06040c18eb91bfa1d7c3bc92350e421dbc2af9119202e39d4260848b0906035c3ae923d880646fc7f690e91d9e42541ee8f1aa47737948f452398802323476783cf20c945e61ba9178a46f0df41f78e68a2333cdc8ba8ff11d9e0fbc1f88d530a8215141ff84011a821d9421991189ceb44cc29d8da7080646fc73a81c91da247c47f652358ef248c43b687210806470267dc2010ef1478e08381172031446e88d8764a34f469c1f54f338ebe03647698d95011e1d7469e850d092e355c79991e3208d33d67f681c699df1dc414683071ee9425664b8c931d8542460c190289cd309047344dbb802e41ba699c5d9022e407a71ac37d07de408a8f8c1870ef2100c8c98c9d1cb9363e3b6838502fa363c08391f12002411488185f323063a743ae804102c147c61c28403242d440e7ff91031b63090c3ae4d4ba24245140a18d40a3830e0c8e04c43934a152c4d14ea383d23a8a90fcb311f4e3f0c90f522ba4562af2906ce8524193bb63af84ef21953a763ae8e9d0082025c74a8c611cce0fbc776513587e234f26c0cd3d1fce3b0c6508c971e3548ce0c78db6a4631ddc38f87770ea21dc408a86df0dd645048f287770ea21d4c3bc92311316266c37286ef0ede1dc414686f324660f8c4de8dc9030205ec0c183eb0e7e2fec5f58dfb1e8e35cc5e68e771bd22c9c73c8a87171645a458289391f3a479c4c08997136e3f0438e85a10b2e1d8c5078a2720fe08048ab901f1b5a281c0f4875f121e287c3b28a4d1cfe456c8408e9121463eb46b28ddb156e37948f4897d132626cc7d28a031436391c7428d69156a2b3c7d791fb014e062404780db0396071c8728e2d183e369c22b876d15aa14ec6c0908b226a1434576914504e209b46218d4aa3f748943b8900f1c9647ea912d2250ee148ce3bb87510ea61de4918873f17f62fac6fd8f471ae61b945e68e771bd21bbc3b78771051a1cdc36f86eb0de648cc0c1817b03020f3c08a8db11aba26f48a091e51316266c49c8f9d23ce26044cb89b71f82372479b8b270ee21de473c8a8717161ddc3b79169160a16842cb88dd0ec6283c513907f0402455c80f8dad140e07a43af890f143e1d945268e7f22b6420474890a31f5a35946ed8ab71bca47a44be899313663e945018a1b1c8e3a146b48ab5159e3ebc8f8875d0a1a125c80d854b134626b46f589ff142e3f4c7e68d6715662b2c5738fbd1c6a14ec6998abd238a3f147e78f671f3e37346ec91511fb138d63b88e2d09061db416b8e3501a547c63b79169144e45048f2898b133624e47ce91e71302265c4db8fc122ae281c50f8e7f149a3a446b28ab71b9241fc8408fad13663e945018a1b1c8e3a146b48ab5159e3ebc3bc8201164e1dc473c8b8b160a47c4788803b00861db456a908b2242451405583231da640cc7258dbb031210f40e59091212a369c8388ca9029936c63729233137a1b7c375914123ca1ddc3a887530ef248c44c5899b0ee2045449c8f9d23ce26044cb89b71f8237240c18f370e7e2fec5f58dfb1e8e35cc5e68e771bd21bbc3b7828d164e39e45438b8b0e6e45a458286f3218e350c70489b11f4a28247ad85a10b2e1d8c5078a27143e08048ab8e7f203e36b45018fb503d21d7c4878a1b1f5a1d945268e4722b6398c7488e852146125c24a8d651ad2376c3ae8ab7156a37948f88f11159e47a471680431f5e25f429d876d15aa264c6d88ced19de422c5778cf519f64002919c7770ea21d4c3bc8771022a3be288dd11b1a8548c63b8817d245f045477c522d9b321174814522b8bf62aea914c6530cba34fa913c665022a1dc2911c3b32445489617d83191b01403e3b88d3d1c960c1c80751f18ee21dbc7f391f0a447399c7828187039145963af90ff22c943660839198a2d345a486c875ca443024469e521f971e3f5a90cd2190ee1487627a9028a437111c7228748a433402490a8d8f2051485e7c086651d9d48563b884f52011484e4d289a32423152c0b38764a41f24ec6c78938a41b35a455a908a9b0f05f46c3520b8ef208047f25113a0163c6c808875d1b1639542f4919d1a6640e266bc7650a7636c48b8901b20ae335c889877ca4130dd42029022a40f0e148285205979a39dc6f45203957a17dc55d52019dce25ca8ffc6ef0edd47f63b882c323f70c746cc51f98eee0b0c2008ecea3ef1d142ae9048a3eb062478a8e5ca3e7434c1f68742a3e30bec6c051ef88061de28f6c49f0ec147ae3bb84031b36408c1f78e669bc70eac1be83e29b37061c6db8c57039135fe1f283e30756399a858ce2907c538ce62e8e329d133a243af90ff202d34463b89019230a344276fc0431dbd471e2ce8766a29b1dc418c8edaa28f) (q (ReplayFast.packedGroup 6 0x2dec3498683230648f473e8fcb1ace2acc5658ae115ee3e6c5978fa71fae2e3c7d48b2d1f922bcc56e8ac5157648ac6618d432236354c0f48f77247e35028dcca87137a47947ce91e7130226744cb89b71f82374c6ed8de523d225f44c989b31f4a28247ec8dd91b9a3eac6f58a051442455c4ff8a1d1f6e285c7dc8fb11aca2adc7cf8f671aea3ecc6b48ab5159e2b9457d8fbb1b923d6c7da8fad210a3ef40c49173216a487c5598b2f1ace3e6c7e68fcb15ee293c5268e7d15c207a47bb923d1592060c8dc84972456398a83fd2310dca1bbc36f86eb19f61d8c6fe82db0ee226f48a091e5241e3e748f38981133a265c4db8fc11b921de439f8bfb0e422fb46fd8f471ae648145c482d315aa174c888890f0ebe48d48b98a870e6e1dbc8b48b0518ee441c8aa8a0f20fe45748ab9151080647c45038a1f241a44ac46e8de71ba6125c6ed8c271bca3e648f48fad12fa264c4d98fa51406286c7db8e911aca2adc84290871cb63f646ec8dcd1f5637ac4ff8a171f723a146b48ab5159e42d45728ab315f6359c7dd8fcd243e35d45978f671f363e7c57b90c715c248ac5644e5b91ee396c47a51d39346431c9098c5d1c0544ae2ca80c9038d4836888850d0ac6379c46e84c30982405a8aec37d07de100c8114c27949e29340f48ea3204e478c0c185ab2035379e3ae80971bce29340f484351b26409a6f3d14123ca0b6c3b8920f1f3a479c4c0899d132e26dc7e08dc920fe0b4c63b915517124444487875f22e62a1c6f390811f5a309c3b2915d1886456c50389b12146287c7d28ddb1cfe280c6f28e91143647a46b2897d156e264c842920c984f2a1c8f28f9d23ce26044ce8997136e3f046e4907f21023eb46138ea3140e030450f88c31cfe374c7488ddb1aca379455b91e9210a25f44c989b3241a3e948954de78eba025c888890f0ebe2a1c8a08a270b1645442018de703d23ddc21a8d929bcf1d748b987652236310c8ad8d5d2456470c6e78d97003635042188f509bfb2b5437285d30ec633ec888890f0ebe1de491a917324621c845f68a870dde1b7c37586f30e7a37ec39f8bfb0e6e45048f2876f22d22c146fe81e90eca29344de915d1886456c6ef90a31bce376c8f38981133a26d47e08a071eb6283c50f8f991f5a474c4c589971e2e26c46ac8c6f18ee441c7d291551406286c7db8e911aca2adc84292070ee22e249078de51e8e47a46b9897d240a264c9068a2723ee38742c585890b1a14d48f0847d090e446c7329049022e131426391d11d8218942f7904519fa40ea906ce472419481e08a82fb1f1b0c647c651f7944e162c2c4911b23ee4124363855b2265474e0be838523a6361c29c8537240e0fa4814877105220fbc0ce8e671b1e469278bd2310e421d8c3bc8dfd03d21d942e98cfb222248d478b8117098647848df8fed1e653c5e91887210ec61de46fe85d319f644447598f17022a490a88ccf61178d490e20191bf1fc23fb40cc80d90b2a071a78bcdfd15aa1de467d876324621c843b88b891e2e490c2ca8403237e33d2921c77924621c843b191bf0dca1de439f8bfb24621c845f68dfb1e8e35cc90285d3150e1bbc3b7876303d229344de876518861b7c375914119f644443af915b22ba3acc39e8a0f22f248d48b98737160a490c8b490a31bce479c4c0899713623e94501890f1bb624ec6f291e912fa264c4d68deb13fe28747238e851ad22ad446e91e5133a26d47e08ddf140e3d6c5108f991f5a3edc7488d65156e42148a884031fda073488c8ed101b2035c60f91550222040c6a5908aa487289c2018fed0b1616240e68ecf01ae41248fb83851c5a156c6d45119a3ca428c6f391e7130226744da8fc1140e265c4d88fa5140628844878ddb127637948f4897d132626b46f589ff143a3edc7488d65156e3f646ec8dcd1f3e3d9c50c8fb91d0a35a455a8acf15ca35d47e68d6715662b2c5708afd1f762cc46ef8f5b1f323eb48428fbd1f9e3f146b18add15f23e6c597921f1f4e2de45bd8fd70d062e3c8c18fa9247a2cb47e390a71f913c5e39081991fc137f637292310dde1b7c37587210ef245e456a85d30ec633ec888890f246a45cc5f68a871bf61cfc5fd914123ca1dbc8b48b051bfa409c75c8d33203e262c0c089bd12763acc08a8103133637247ce8b8923ce26047a389971ae626dc9028fc11e2e446428685630aba38246eb91b9141e1d7480b89a524560fbc1f8818b20fe13044d889f711ba3e945038a03143e286c7db8fb51f5a420c8f892431a7a100491c918d1186035c6e9803b1bb645146f2908723d225f44c989ad1bd627fc50b8fb91f62359455b8acd15ca2bec7dd924115c22b2455a8d691d0a293c0ee8a4ca487062c4fb91690326313c6a088f5224248fa920d1551a7a487c91c8b2f01ae3e6c01d914515ed3c5e37286ef0dbe1bac379923119f6174c4de91411bfa34cc3bc873f17f61c845f68dfb203e04543b88f471ae648145c4876322223acc81391790ebe48d454387370ede3c5c8f18ebf0982157c3ae92372482490c6db812b1a8210c46c952439d7e1d7491b91f0a4831dbc75f875d246e2374759893b1316243c8b98b0521da26943ae88f722f245a44fa8e011b6e0fc40958d41224248fc69e8daf08023adc219918ca47f283c8f2899b1f3a479c4c08997136e3f044d88fa51412) (ReplayFast.packedGroup 6 0x285c7dc8e851ad22ad485a8ab31ace3f347e98d75144e3d9c79c91511d153ae62079030a3cb2b245628ae115ba2bf47554e398cfe38e274ec499202d3d3e8b48f4f0edd434686881830ecd434e86987629f1f37445c8512ba2561d4416d8776a2570b6c89587670b3a1dda895c2db22561ddc1a3859d203e08043bc512b8eee1c2483d833d088e44ac10b91171c2a37fc689cedd0e9144ae1a3877920ff167477c4d818a12443263ec779042237fa71ec76f061a38f279ec9f5031627da89cc75f03da44e2644c0d31912036a67ac18519e938962018e04a02b178480a4ca999520e046bf50bf87660e9472b517d95aa45ac7e84eab95f237e475591729c8b3c546ff4e49a072200480051af989e46ba8b9d20522e62cbc90f51138dde1d1a67bcd2f200135c606f8d70a12337e490f8b2f1d573e6c6fb914f15e547562018422a47304b40988ead0eb937f60c4902a9e770a4c6cc522f9e261ea48154e318ede17847184c83988e34f28e0d1c10eed36a60c185d52041477e3bb82df23bd326e4c989951316430c6e64cd59ffe33548174cef9c5a0352643d051190e408a8e5d1cb0ec542f672e8c9d1ea147c63bc84030312061c8f88d3d190a39728e5d1cb0a1a1de420182010dde1dbc37586df217a0fc48df82d319de108c1c2838306fa0dd43b68483193607248da8da9190617340c1922e99371de41009231030e464c6a08edd084a1c6c3a44c838ef2100c21183830eda199424183851e6e14341009231190617340c1871b1eee40a48138765022e07cc64d903f0e921a0c76e8ec2a17b472c3bc840304021b94377876f0de61bac36f90bd1fda070c0e38da70312061c0c28d3d0eca355c1648f3b080608046fe8e6724721db42418c9b1e6e1b447674c9b8a1a14ec2e681830ac2444481481171d1142f63bc840304021b9436f86eb0de61bbc3b79231239642f4879850d212a326c18c8c9d193e1dc470291d5077e125c7558dfd1cce47c48da8d530392443462e906721221db474f91c103061c9439187130a76406c81f9041207611ec23f84eb19ee4742848c7710906463c7f8853b022e13d48484eab8ee214343b7837d07de38d4211859d0e4a1c8c16f903f20821db408b82911d56120c7518d8703061d94889853aa17b1de410090bd0ef2100c7f681c70312061c69e8e5d05923cee1be83ef084542f67618edd0ef2100c10084270e921c6c71a8e5d23e207240e38c57217947563af810723a942f63a48f1f0e363f8405e902aa3971de420182010dde1dbc379875d246e025c8e590651cba3b0c1de83bb030e04ac85e8f3b039202ac0568fed18c2317464d8ca51d2a00fc3bd80611c91472e3ae91cb012e1bcc377876f246e1de420182011c8a464c7028f510392071c1de83bb025605146308c5d01563a5401f877b00c2413411f8fed22fa327c7244e45812e1bbc3b7916d080608049188c9d1e763fb487981c7031234f416480d9022e3c548c74f3b9dba48c4377876f07e208fc8df82d31e761c6c2208748a3971d743bc8403040248c4377876f0de616842cd91cb1c8a3f8481190bf1c4a3cf40c390bb038e31f40488c891b013cf63bc840320463f84100876f0eba48dc7a88e5d193a3cf2712c291051a0f748048e252051472e2d086f30dde1dbc3ae92370ef2100c100923123960fb483f8f511dba1d2291cc28b07060faa83fc7790b421d748e5907f0b361bcc10086ef0806061c91c912b1d9d48e63b7877904021d742018187039231840e3812b2472031c74a4fa7a10e2bec7dd8b3115ee3e6c5978fa715e63f245968fa91f422e3c822cb91171239e46e85239882a1de40cf8091204e0f3c1ee923920ca48667f38d3ca39741fc37986ef0ede48dc3bc8403040248c47f09023217e0dd48e581872176071c04f809119121d7c69e909519363c6c148828d07ba48628e5c779040248c47a88d411dba10943a4507f8de61bbc3b792370ef2100c100923107e2028481190bb06ea3d446a08edd084a1d226fec40302fa0e1491183e8a46b0fc4165830719f708fc79d4c9b993632847615231a4621c843bc8cfb0806470267dc6e50ba61d8c67d91110ef248d437786f324621dbc6fe90bf05b61dc483f898b02fa0e1429c853720520fa475591cb2206400408b80cf076641146898f8f23063a740b0507f8ba61d8c67d91110ebe48c46fe82d30592446c3bc907f1a7a479446e8403031244aa88dc8f711ea456c6dc8764a3cb48c43b187790e4247941be83ef0806408a8f2d2310dca1bbc36f86eb19f61d8c6fe82db0ee20b24169907f1a7a1de439f8bfb0e422fb46fd8f471ae648145c48ad5246a1cdc3b78b0523c9483e6a0837507fe408a863d0c72426380a8d8cfcd1f96293c7e78c432361479604785d322221d7c390916908063fb40c481c7039a162c2c491e515de2bb4890825d04d2483c6a08d5d22363ae40818ea2a41f315c6308db720de07a43b284cf1cc93ae66a1911b1aa607a47518d411d7204440a4877aa3cb2a1c4de914123ca483c7ce91e7130226744cb89b71f8244444878e751ba6376c6f291e912fa264c4d98fa514123f646ec8dcd1f5637ac5028a211b923d6c8ab89ff143a3edc7da8fad141e285c7dc8fb11aca2adc84291d31f3e3d9c6ba8fb31ad22ad45678ae51f7a023c3af917315f63eec59891b916f2))) (q (q (ReplayFast.packedGroup 6 0x5ec3b7911d1c5a122487480daa23b1d8437586df1e36085c0f481f102fa06040bd90d10ede44cc29d85a11b4e43a4866925101b63b7401d911ca2131d7c3b0850d1ee23afc24b848320361bac2629170a19b085c3b790bb219a40ca88ec7650ebe062c0c4911d1a7a133c8848dc4a19b0f3c7348e66996b48d43bb81150ef239ae2ce8201203d311e6238776a32b189c3b64c4783e616748b051a7a46a1ddc2cb91a71c2e48d43bb877924be1a5c34d869d022a08046238ea31df2407c6d6876521a205f40bd818103e61d7c3b091951c523b2436f86eb0ede4984735874921a61c1c65a818b031244742628f6b1aae34f418390cd201a1db411f862f0c4a4354368875d0a1a335a65ad2610eee40ac91f8cb5234633bc7f68307219a0d4c3b68c2b21aa113c8da4cef8b4203628dad1b50a7532d609a8cb50eba3bb406c8fed060e4032615d2610eee30ac702903307d6102419b85a101b2034c67780ad1fda43348069071047e0e4484b8050985749847338c5724a207247f68457060e0d4a735c76f24c21bac36f8e2921a21ddc76e8739222e38546ff8e05066e0c841e78e6b038e07247f68f491b4e30ac119823f047a1db43ae91a321aa462a735cdff0332065c0c381891ea239ac11e8f14a32b43443bb869b0e8e3dc47ee8edd0eba42ec8ca876d0b4249228cace170c4e1dbc9309195014e168406c5195a32a0eac1208e69079e40cc19b908aa32b399c64590331a7a0cdc11f900c988f48d42ce8776a34f469c3728760a34f1de491a862d0eda1ddc08a82010b4216749248ef91b5a1d748688f710ebd498617d831906a548d691a8779040249828d4d0d307da1d0a930d2610d3646a486983ed0e8546a608a901f0ef216747ef5235a4c20b6c3bc925f0d3607cc0f887470e861d7c76e90d3246a434410b8f710eba100c85d84231b0f0df47a852358d3607cc930874321a61de408a8fdf0b3a3be2930c2db0ef21a6c34e81151c52466493090d307da48d46c38e1723521db4317862521aa469c3b087491dba311c8ca858f1df146560f4876507da434c3a48edd0dd61b7c70e875f1c52434410b9187232a354c1e783bf1a863fc42cb91331d9e15742b18e15203240ec2d385f920c1311e1f6858f0b2a3d128d3d1cb0ec146a691a8e2924c20fb41f783f121a6045434d91990ef2497c8d48ec902f61dbc3b087491dba472c7148e1707060fac73383bb0ec246a4868875f05b61a748d3859723f2470422b835305f634f42ca80d901a649240518c4721ba1d7428684971d7e406c2d4819302ca419a8d3ce2905b6165c8d352358dca1d82930ce2924c248d46c3ce171b0d498693081150ef23be42ce8fdea46b1b943b0526185b61de49308403084549863b08e1721a2045434d919905b61de492f869d07061db4313876f24c248fc286856320561d7480b9235098203646258f1506a60bec7f65261822a0b6c1c1876d21aa3cdc89991ca99832bbc576912104ba09a46a08f491981497e34e8eb30ec134c63b88751208134b66968d310a754976316876ca47f48fc3b04d358e8634d43a4525b8ec6025c8a45259958a3e6c5718af6a2bf457c3b34e979f023a5a92bc7590e85495620881bd01b1436e3b28a4d1886436a929d0a90ebd3b161458ec4a15f362c24b90af235949460e587c50389493e6238ecaa49b1de4655924b884a3d42924c2d71fed47b68f6876e9a6f361469b901a9907327c6468c82a3473cdc70d91a307d5491e91f8db6a48b1d643a34e499c921db28eac2db23a94906166900ca117403478a4d4b8b52339a921c7bf20553cce3b0850d1d5942a624f90169c2f385c8544c8b9cce3d446459032a34b41ec33787709aff35fc73387d307d1400e80187eb205d363e3b887551e3b3c743b84e0f9c1e0c2c80b51f795ae45ac56a5207a3be1db28cfc7651a521ca48cf4f179ffe31066868d3e984f44542e38e19203d3dce3b2872b1ee540963b682df204933be7168cef184e3104069522181424882613ce2d19de034c6488f789bcf10047c14f8b9f160b247c1520da41a02740478fed1c960352906c0d301b6029c725515d99424042835d12703fa41aa82ece3720b9322606d8c89190535b677d8e4ca393419481984092391364e6c987769c1b434470651718aba45c27b0cf611ad936266c4899ca3cf36244cd4f9d9f3a479a91fc5150eba04dc3b1511582161d7c27b81170ecd3d2e1478f4aa33b46743b04d9b9b361d8a6f1cde3222933ae6758760a17342e43b04e259c4a1de2708ce110ec538d671a87769d473a8c3b34dfd9bfa1d8a85dd0bb0ec5345e68b87629a9305fc6a450d589124352759c0931d65448e3729122a2031204880517ba2f61dda661c4970ec13ab67568760a46f0eac91b522fa45e1d8a72ad0d11ca9326664c875ea37310b422551d3880e34f28abc76503fe10a47a04cbb98ae32ec6a0513b9dba1d2a64dc6e30e8545f656e8adf22fa2b5a8f4c33920613f7e3bb82db1fbd37968518ddb1bca47a451391511c8e3f647428dd91ad2378464d8ab5135a2b246f58ae113fe2bf450b8fbb1fa644ec90f4e25841238927add0330f8a40c26efcddf20fa3e748f38d89133626d47e08a07143e3e647d690a31bb637948f48983132e26c47d28a0314363edc7488d65156e42147988dd91bc2264c4d68deb13fe) (ReplayFast.packedGroup 6 0x35e26cecd9d0ec94aee50b899325754b1e32a865f1a7d49c65728feb15ad37b66f692709f773eec92c4d659aca498a962cac5159a2b9c570909195ba42428a5d14b0eb94b0e890921ea5831dc433384ef1b1d4afe5bc8b7b0d0e1a143be4f95813e04b47944cd3a51e3e7a798cf3119a63e5264fcc9f24c5450e0579142a29f049c0c68db69a9f196c7ed4fbd9f7a353c8a78afaa5631dbc58292b09e5307b479452bd918612fc46252bb935a49e26a4c0651a914ae63b0905b0fce417a941c7fd20b144fe74b8665227d433e3b28a4d219e3f349414c9f9d22359294ac7f720b14ade63692b6a4df0fd473851958ee23a5c16f91952081359e6ec8d671b9a49bc7cf8acb25294ab63678f85890644ca6cec763030a08246ce81c7039246f41f88f85086a36ba64acb03192a4ab26cec1ed1b3946ae02191aaa027324c6ff8ca5192e404a649cc93193e404a812cf370d9e409295bc2c91af144ee3b381f11e8a436489d52b58fe24162959c76f160a451490f50fd9b5644e27c4cb051f7a3e246f4876f22aa43f26edcddb247540be81787e320014ac6883921ea55f3e9c9028d731e8d337e66f8ce320c543e63b786ef21f14ab6576921ea52b4a5493e50a1a14212f287ed28521fa3502955d23f203549de93b8dcca5533f344c98fd3135a49e450b5295a52a3f12952c76d20024a9481752a79ba6376c91d897d132626b47d589a51b9a16a46ec88f71fb14a963f18db12009309687280a718494a8e0b18d40a543070c3e081c4a53f1bbc9224eeb9c420fac0bc8eeaa53b0fa47149256a53745546a8900c9b7706546dd524d994e493294cc18924a14a5e3b882ff22993ab63b085751d593d3e7a78fc4a52b3d9c7e74f4f9e9e3f3a949d23b1bb63774488915b1fb1479e8f387609f373e6c86e5291870a49d2947cdd91b994a367558d3e9a331d2468c903ea35f327c8d78d3c98f7408c63d8ecea50b2c143b78cab22423e249424fb39f6635a2945c24120094a0e7cf8d671ece49bc7e78acb1f8a4a0a8f3ce3723cd49ee3b090d124f647628d2d1a50cd63b3a631d06918c63b2a944cd6724de2b2c93e5287a4f6417a6f5d271137a37aa942d21f1bd14a0e573927ca50310247a8527f8eba365c6e7800f002a1dea93ecd6315c645f4848cafd212145ae8b5875ca123353c848527b8fda406a84bc3830eed3f267e4926ca31711641f24cef99de3d1a83ecd7520f949967428d699ad24992867c9a5219e268a7a6c76d15aa3d348c54eab8eda2b549018eaa9ae323dc6b888f4a3172b848c551c5a38a358c8fb8ae3212d49e66f59270a1ef3a147e68d691ace499487b52779fb2376293ac4031d9d49ce7a883ff1a8141f67e68ddf9ace49ba68ec7451a3a3cd287bd26f243d423684688f49e9f3e7c7b350db8e561d127b0cf611cee446279ecf3d21b5311e6238f4f21ee3cf46ef517d9e9e45f291dd0f72475379679e90f71e9e311c6f24fa7988e3e9a8d8cf3d236147167a78c47238943f662390fca38743dc7a78c4723853f1e79e90f71e9e3f1a73ecf3d21ee39f2741d0f71d053d7e87b8f5e9be7311c6f94f57a1ee3d5a6ecd0f71bb135867a78d609ecb3d3c79e90f71ec93f467a78fd09fab311c7ea4d639e9e358a73dcf3d21ee39ea844cc4721113a2e87b8e8a9d1f3cf487b8e8e9f5b3d3c7d64fa3a1ee3cf47d14f679e7a3d9a6e4cdc91e7a41f26e1cf3d1b92370a938cf3d13fd49be7a78ab2a4db311c5964d899b1226d27cecf9d130549ae6c489b6a4d33cf450152679e7a281a932cf4f1569498e7a78ab6a1bb311c5975259988e2cc28d1cf9d1301371655e85ff1575425e57e9096997f32fc7c1508d91ee42346e24d199a32468a85acc5918b63d027bcc08f1ef1487e6238acf15962b9c57d8fbb1a9e487c85a8b2f23ee4962830c28d217d3b6620181c8a017402c76c8eeb85123baa777c289051e3bba644d11509f6322464c503b8ec6024c6db4d9d830a3672845c8c30f5e2312900d20112e9462e562909795ba42466238af9212141c63b090b90e5238228dac75f093e411a796c6e50eaa1d1a8f3c7611cc61fb482f51d19c6e17e48e84dc99b1226f46e44d899f3a36244c091e722d3430c4c54f3d9e7a1d8a7a7cf4f0eda45a4796876ea06f38a488f903721613e767ce90f79276445449c4f2d9e5a43dc3ae4c2b9aae3daa755cae1158a2bf456e8d4f1d5533be9028d7299af1b7c66b51a39a2a34fa66bc7290e8d3c9670b828d0ede127c792516b9b9e006c6cb5173988e3fac57d8fbb1f7a2b2c73b8bcd1bd245cc85a8f9b15aa2bdc8b58ac515c540365bc8e3916f537162698764987705b461d81689fd72b3c5728ae715aa45ac5644ef59dea3fac69f50cd9b2a39c26d8c5e91b61447678a9030a2130e8c1d48d409cd7125c2898d84a15342a43af4cb59956329c6168d731b3e37a292fcd8519d2416a623cb291c2e2c9a91ad2350ec5469e2bc8d84a46b1a6c08a8779246a1ddc8d3833d188e497c71487471dba32d41e48e6b042e40ca65ac777022a41fa92fc1150ef248d43bb925f0b3a3be292fc11524be1de491a91a7068a0b5c3b68c4722561894317862706860b14166833d0eee1a6c34e90d102fa1b4465a81f103d21d94884875d223a1d1c76e90cca23b3c6c3bb911d247e40ac0c48d3d1942433288ecf1b0302)) (q (ReplayFast.packedGroup 6 0x1d8c0f6907721a638ec3b78d491e5204bc0938f95030a3e8479b838906f205448258cb11a8238541d281c92542081c10280ad015e029c897900b04b609947a44fa18eca3c2c86b87610ec607b483b90d31c761dbc7948127025e35fc3bc513b8eca435c3b181ed20ee3c2c7bb8f29024e0e1494e87789e17435c3b281591e51444688887770ec61d94785859322753c2e2cc8776a2231d84888876521ae3c2c7d087670aea4a0a785c76122521db47d08f0b0ec607b48a7838524024524708875d025e43e46bf8778a4031d9c1c2929d0ef13c2e8688f0b25071d9c88a92829e171d9c3b090d10ec607b41c287fd22521db43b3876320b2164c27a91a122724524828875d05a63c2a89cd0d307e238ec89c876e9f431d8c0f6817d020e3e843bc5111a22216443b3529da1a60fbc733929ca22316443b1876521ae05f47bb513b83da3d1489d911103b636826facdf71fae2e3c7d48dd59f9237546fa50d78ec6435c3b3876503fa444286bc58f1b69394e729876ca0f3385c1a29008a15742ac83c4e5da2a6354471c4fa183fe08c2698ce17052634c2746d2350d5536767338d9d1a8136d63fb8db49b3b0ddc1f24db58ec6024c3b18db503e22a145138a0f137a1d846ce8c431f82287c73f81ed149a3a446b28dc91d1a3eb44c58fa11cba166c46e91511ba6435c77e905909ea24446ed8dcd13623e9450d8e471d0a35a45678faf25962fb49008dab179a2fec6fd87791e8e39dc2018fdf1ae637a47c18e3524da408c8e08b891ae23cdc3b68ad51fb23fac6ec89931e7a377c94f9195205630f491f8f171fde029c29d81c52216387c385929b194d3c5e69e9155256146560c381891f114a7e3b68e970ef21d8471d929f1e6646543138edd0e561d7485d8e671eb6454c3418d511fde3c5a86bd2011f4239743b1859b1b56167492a4ee39dc6108a92ac7630ef2100c8de8f831c6a49b48f88d3d2056072462b90bca4031d8c6da81f1150a289c50789bd0ec236740f68a4d1f4239742cd88dd22a2374c6d5898b21a606641f88d711fb2377490092551dfa416496584f517da47044888dd913263cf46ef8c3d95aa289c621898b11ba45446e98ddd1b9a26c47d28a1b1c8e3a146b48acb15c23f0450f8e7f1d2235943b68feb1b923a347d68acf1f5e38ec582876f17f637ec3bc8f47041e08346b992050e8634d471486eb22824a3c7cf8f671f9e3f146b1917d1f4e441c6bc8fed05b6036c0e28b89183e49f48a28b79051e30f486b52018ec636d40f889bd0ec236740f68fa11cba166c8698e3b160a1dbc0cc8a85144e283c6218fc1143e39fc5268e911aca37247468fad131623748a88dd30ec636ac1f88d711fb237746e689b11f4a286c7238e851ad22b3c7d783ef17f637ec3bc8f47080646f46d7912f22aa42f48838cab240225f44c98f3d1bbe3e345c4921f240a35cc2ce8bec9f1b44ac7c64db59cba1d8c6da91990ef2390c89a87471dba16749055135a1a61d0a6dace5d0ec63e842cd8dab1b6a434c7008187226a06cc9658e351ec544d63b1859b1b5644d26dace5d0ec63e842cd8dab0ec238ec3b78db51c023c340c391351dfa3dfc0d9905925960b4c81184f51a7a372c64c8c93194a1de41d98f5aa26b1d8c89a905923ba13d41699012a26b38048f785c30ec6471c71a91349b6b2a1472e8fa10b3616745f68db524aa3bf48e090590eda2b545138a0f137a1d846ce8c4313163e8472e859b11ba45446e987631b560fc46b88fd91bba37344d88fa51436391c71d876f09ea43f45268e851ad224446ec89931e7a377c5658ae11f82287c73f8fb11aca3fac64c8c551b923a347d6908524aa0fbc5828bfb1bf61de47a3820d1ae648143a186eb22b24a3c7cf8f671f9e3f146b1917d1f4e441c6bc8fed1a7a40ec6448415189e071462b8c1f1afe30f48a24db59f4239742cd87631b5636d2809c779080646f48098d3c9b6b1d8c1f883ef23de46f46cd90bd1a7939763b18fa10ec244540848107238e4a548f78efd23821db472e81871b3607240e380f318ae051c63080bf018236d4767850d0906426272ec7630ef249b48e0876d1c6a3974879918ea4db0b4c1f88f829b3b1d8c7d0876503da36743bc4fa18b3a1dda8d5d1ab0eb93d8e3b190d31c0206243bc84031cce44d427a859d23ba408c1698dcb1a7a324c2188f5aa113434c79b8717204544d63b1929523ba3bf416991f0a0771d8c81d8e71031244d26cec4031b393e3e5628af715ba3e6c5798fc31f923e3c8444df39be63d8a7eacfd51f4142268448fa09faf3f547eb4df59bea49b26c4cd891be149ae9358df09f8336247e05259a4d63f027cecf9d1331468e8d189989b9b3e744cb4de1a346265a6eccdd91bc13d5e7ab8dcc9bf337e492c4df79bee43726b5cd6b24c537c66f892669f833f049334def9bde49a27d2cfa524d137766ee923a9b27364c3b14ca7994e4a128f5d1eb0ec543f687e875ea017402c3b751c9a3921de28bfd2b922fd409636690249917322c3bc4da9a22a36a28a7d14f0ec53ca67948762a27f19ac89f519585b6465293ad2750eed4b2e2ce8766a33f45843b34d259a4a467a8dfd1bf0eed368e3478da2a52b4a543b34d49820a352295ad2b50ecd32fe65f87769eb73d6c3bc5003a0061db28bcd1790eed3c3678687629b7f434c6df52c99c96) (ReplayFast.packedGroup 6 0x487c6ef8fcd1e7a334c5138fd90b2223726b1c7610aea358c77e821b0ef2100c9658ecf189a1d6416d8770989b313c3af8f0b18994666627875f222a13d43b8828d1c55358e62e81990b1e3b643bc51b78a9646da7a7c7fd20b149c656792709d7b1d84627875f0dde127c6734e278ec23d449398e67081e389c9088cc721a2416c1f5849f221d3c1e3b28f411e0e3af28b3c2db1e2a459c8fd4f3f8ece07a47a251a78dca469a76bc77919de4a6c93e4ca5825a0582875c19321d549de93b8f9e9ec32bdc7cf8f9b1ece3f5c7e78b8f1f8a3d847d450d9a2fa436294ec9ad251e2652943d2870ec14a2e3ae813325154a8e90892a29ec33f248be8af29feb0b7c7fa4e53a1560b7c7294cd39fa635d45138f671e72334a80ac75d093640528eecbed19dd4aa66ef897d255148be3bc8f472536329c6b94dfb850e3d2294bce2d241940de64b8f5a9b4b010c6d2502fa05e1db2627c763189e1d9c0f890370ee204348b18778989f313c3bb90370ee20b6c94b87631bf6313c0ce87771f06100c3bc4dfb8b361d8c94b90370ee2042462787770f520b6c06c8dfb245e06e47974dfb8ec64a5c3d48dfa9973414465c8f82a52f1d8c04990370ee2042494b91dc9d5b48fc75652978b364a5a756c12b1d5a1d7294bc763189e1ddc1f88779206e1dc408482db01b24a5c7f6511d8ef206240c38e67223947766278777206e1dc43b182db23b937ee3b18c4f0eee0fc481b877105b635e494b87789caf399c72b83a31ea53bd669f84b31de933be6778dfaa55f4abc6fd4cb5996a37ea7a3cf471bf530b66168dfaa277429c6fb8fc3171e44ec7b04c4fa06e1dc43b181090b3a1d9c6d682010ef13266338876ca02b1d742869014a1b32be46fa4f23936249aa8e9c97d1f39379e1648de6a41f483c3bb4e138e561d1275ecd3d031a322a6fad0a71be9381e4d289a324264a8a631cc631ea140de81b87590ece1d8c0f88779020e458a8f7d1331aee3fc283cd0ab20f140de3b180930ec640dc8f7877707da07d47b78e071d7a0e8c6e54ebd9c0e47bc3bb8763206e0fb40fa8f6f1d7a112c6e584250ef13af63b1903723de1ddc1f681f51c0e3af418283111c263e0c04991d31c01384e85587cd1c25474e0c491d29c0f1d8c81b91ef0eee0fb481184030ef146e61d391b89d7b130c3b091150ec640dc8f7877707da07d40498dd71c023e2c7538ebd0ece381c3b78f2321b23612703d1150ec647bc3bb8ebd1b5a40dc0fa90210ece1d841f680931bae0c4c1d68e069d7b1d8c81b91ef0eee0fb40fa80930ec244547c58e0109ea3af46c58ea71bae32643b786ef1b0932663b183ed03ea024c88a8e011932313c94e8ca51a7a0b4c8ee4ebd9d7a3b5c18283111e7d3e2e7c587769e4707d47918311093e362c0fa8f231dae0c1479f4f559eaa1d8a7abcf571e9e358a8b0d1610ecd46ae8d5876e99b3230c4628e7519b1381e3b181f51c02062c70c844b1c0e076c8cc8e651caa3e1a646cc8d192231f27accf591f2d47be3b1903703ea16743b38107233e1de294ec313075a112a8d4cce50ec144ee5c68dd51ba14a660539298a2fb358c8be50f18ec6049c8785037a06e167489d50d788ae117487951d1a3a217bc71b513ba2761ddc1c2877721ae408c2018778a1af1d843b1877721ae46a489d90370dca1de494e812723de100c93a8187027207140628160a3df163c81b50d78ec21ddc86b902308061de286bd1a90dca1bbc3b7913b02fa434471487630eee40dc1f783f121ae445482c87fd23de3bf43bc8ecf244647c40e490651cae381479381c7027a3c146298c9d235e3bbc6678cd11dd634f46248d46a1af1ddc3b183f107de283c86b8c43227646a437289bd1f82287c5e686ef02fa2a148688bed206e2fec6fd8dc9234a2374049912923421db456a8d7121461de47a38d73240a430c20191511e86485c7ec8b891bba25f47ce89b11f4a286c7db8fb51f5a44ac5138e471f62359484291391e16485477e9223224544e651390c322522b543b6876307e20fbc507891122724a3c52689951d0a3cf46b48ddf1fd63c5c8ca80a701b60554928512b8b1e40da8d2c7770ec60fbc89d91a902fa434481b84fb0b224ad43bc91ef1dfa49d48d292232256448c80451a9a2761ddc1c291a92046100c3bc51a98ec646a43bb50378ece041c3b1913b0ece07c40be9020a27744ec3bb859d0ece041c81b4cef99de1de281bc7670ec63fa46d6513ba27640dc6a487611b6a1b94721857f0ec647cc3a38edd20ea445482c91c71dfa408c1e88e04a0eb44ec81b8db50ec21b9486b87471dba1d0c3b191f31a92390c6c69075012616743bc902524da3cbc65f90231f061db4855862d07a241047ad832b0d06454c7f68d51188233c2721c4030ef135263b181f11a921de40838e429a9340dc89d8db51a921de4201859d07be408a6a4d037227636d48698ef30ec140de3b1876703e2041c8b18778a223367c6a092c31bd144ee2c787630ece44ec0839198a2771d8c3b381f10b2a3d1476e87469e1713d482c50d78ec6024c86b50778b421dda86bd0d720ee1b943b050778eca1d8c0f681851c02434c3a150d78ec6024c86b4f278eee101c7938ecea1af435c3b1876503da41dc86987611e1638ec3b7913b0eee4444332876d071240dc3a15111a276435c3b291110ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x434c8cc876f1936105c5f68cef1e8e35cc1c2898b22f20f3420782930eda385c1f88c4f0ebe3c143bc8cb71346283c0cf8765149e07a43b089bd150a1bbc24f92570e8a3c947fc8d1d17163b7469c85df2062450466c4d61a2f20f342078d6103b2074c7024d61941e32dc4d183ed189e243c1f8875f1e0a428c6ed90d323321dbc64d8385131637347918a1f13622fec20b8bed19de45e41e6840f05262b543b688dd0ef239e45818dc9033e29347cc858f144e454473f8fd91d2237646b08993135a37bc50d8e471d0a35ac842929120ca40c410d8edd150a3c7c3a28d690eb21bbc37486dd159e49c45c589bf22823ef46f29279251e48ac50b8cd3219d4a4616d8319067e35e28bcd1990ede45e43778760a2f30b6c86991990ede1de41f791f30ea645e49488a851b8225d44b981471a82357c8a084031e02470479b876d0bbe14a48164dc1a1a60fb48cc876f193637041c2898b0706103c5fd8c4f0ebe47cc3a98bed19de3d1c6b987451dba495c5c583f11e0a1de465b89a3141e067c92f83cf20621d84868876d0ebe1dbc3a2849f1a3a26f461d8cd9149e16b4526529187da313c3af90d323321dbc3a28edd23e6495c3bc8cb707e208940f485d70bb21d8461d91fd0eca127c2a08cdaa4bf497c3b04cd9921e428c6ed91d31e46287c4d8897d132626b46f78a1b1f6e3a446b29279142e3ee47428d6924e22b546e48fb51f5a421416d88dd1cf20c6478a8cd91fb24a44669923d1f9a377c5658eab22de44546bc525fa1a60fb48cc876f193637041c18ad50eda0e142078bfb189e1d7c8f9875317da33bc3a28edd24ae0b6c1f88f0516061de465b8a0f093e15d479a8d39137a30ec7578f7124be38249158db9078e40c418e85cf19b536e64c58b8b11ba1de473c89a3121e32b41f3916b1b72445480c8cdb0b5231cc5278cd9238536e66cc8f1508ba163c8de4dc185b647cc3a98f010ef1336e69d875f230a406469085a919b61d946e08db90e661cd484d909d0aaa337426a51998b1e4662948d0a31bb6474c7918a1f136225f47ec928f132a26b46f78a1b1f6e3a446b28dc91f6a3eb493c8a171f723a146b48acf1f5e49c47458f671aea3f346ef8acb24fa3f1473e929113153c163bc88f522b6446c3b2831d080207440eb8dfea4371d7402080171d294666627875f23323bf410d921b09ea1d6494a521b87da313c3af8779233208243b2915b0436083c1068efd080632dc4d18a0f0332067c5fd83f107de434c3b8921b118607142cd88dd05b63f6406c80d7222a044c60f87610aea41643ff875717da3c04782898b1cca1bbc8794e65989e243c3af876522b6428c6ed8dd91f3a26c44c989ad1bde286c8a28b05137a3992879d1150ebe127c3a290190b52416a90dc7790ee20fc414692258ee20b6c7788feca33346642ba8760a33306643bc8403038e0fb48699199044a1d848e592250eb21d0a912c77907e21dc414692251fd946668cc921b051a1dc290dce170ef2100c627875f07e213d43ac921b1dba37fc1a090f3208546661f690d323323bcc3b0519983321de420181c707e246643b882db1de23fb2782d0611e0946668cc81990ef2100c0e481c7196e06740cf8c4f0ebe0fc427a87591e16486c8f98edd1c52461c6ff8c8d18c246bc833859d0b4e3b3c75f80c51d29466620a83830eda06643bc8403038e0fc48cc87591de23fb28ccc779080606640e383f1237a3fb48cc921b1dba38146ff90d70632463a65bc3ed21a61d847798cb69c9f48447274cb7a1a60fb465b83ef1ac6319c9398edd0e9149ce3bc84031ea132de65b83ef1ac61d846338575189e1d7c3ac85c90ef21dc49398c3b21261dbc0ea828d1c4e38a48c352738ef2152c908876503aa49ca65bc3ef1ac61d846338575189e1d7c65b854b0a8a48443b28d4103d207546ae8c37221a1dc47138778996f0fbc6b18cb70ec215d4627875f1876331c3b782231afe1de2663cc67196e358c1f78c370ee2424c0ea8779186e1dc4627875f18761dbc1468e6707d638a47134c3b8ec21bbc24f905aa127319c3b08d6307da313c3af83ef03ee07ec3bc9093187633446638e27230e1bbc8874c678ec232dc6b183ed189e434c77e821b18ce073c0fb876503f607e42a590931afa30ec0b78cd1199a331c61c821308064b2c95a83e907d6434461b91e90ee14ad67798760a5974b2c7674cb79ac606640cf83ed189e0fc41f7840f196e4ad410d8c67039e1de475e87590ee2372c668903106323c543b081f7242207ec849816f186630bc7f6906e9d7b4ad410d8efd1d7a4a5295ac3ef1ac632dc2078e0519a2372a75ecc4f0ebe13b420a819f222a03646b183f10ec2372c9088ebd0ede029c8cc4c35a1163f6264dc757193530de627875f0eb23c2a6b1cc5d141e06640cf83ed07e2358c20a8417081e2fb461b821b0b1e072261bc761236e317475e8b050ede15d461b858f039130de3b091b7134a26f462e89731956313c3af890f17f63bf463381cf0eca07dc8ad877903f6428c8498ddb02d625f48e98c37187230d44d891451f4a286c7328f0b20b24ad43b89115051a49846bc4e65950a29347e08a1f1f6e3a446b28dc91f323eb43bc8c4f0ebe1d948ad890f0eb21d5c3b88b8b19de0a3473c838507063bc44c58ad52182264c84289ad24f2285c7dc8e851ad2) (q (ReplayFast.packedGroup 6 0x49462e985d10ec616742cd858f0eee325492887630eee49ac85687630ec23acc10d877724d64952856c777059242b2928c7630eee49ac9289037043e089c3b08eb31f16495281bc7770ec649ac81b8e0118b6372c20187789b971ddc93591df0eda1dc48118f831b963a5c72990791e3a1dbc6f183b30ef140de7598760a4a31d8c3bb926b1ce23acc3b04cc38ebe365404b8cc2a0d741ac3b24eb9989e1d7c3b18eb319ca39c2727c5a30ec944763b2915b1886359a91cc7630ec248e43779243223a1d928f6c3ad23d94a261868d3c9ca3062c7894d278eda2b5491591e4a4ef428c6ed8dcd13623e944be8993135a49e450e8fb914323d9c8a892769acf29348518ddb1b9a3c8c4d88fa5144225f44c989ad24f228747db8e911aca370c7cc8fad142e3ee47428d69159e3ebc9388a2722a23cf47ec8d6698f334f49108c789f7f3efc3b08e0923cf479c6938e5098f3064c63c4fa79f4e33ba850d0a120e5344e869843f1a2547ee3b8828d23f53f2e7e28fcb251146de8db8e4e998b33143af4c1f9a02475a662cf6b2031490e9218e70a23b30ec2d2874699eb100c8114c95a4d632543bc51998f1e380264ac59d1fbd39ae73587609d3b3a743af50fb98de31dc87d82fb192932de7bc8d3d032640aa6cdc1ef1dfd49ae93581851b3649ac65b87590ee21de48cc83f10b1e36dc1048403011e33d478a84351bfd366e935877923320fc41f781a10b1e08242018d9b217a33d2912c44d07d53c7e91f8d951b6d330e3ae8cc3202d49ae9358f1f081e0fb465b87570eb21dc43bc83f107de434c9128187223a372c7338edd198a1d841f3828d23fe1d12912d22507da32dc3ab87590ee20a343b78f1f079a0f5c60f926b0ef20fc4869858f25323c5475c8edd0e8a1bbc3b05225983e32dc78f84150ef21d648cc83f107de48943b7858f2532494481b8e2b1cce02e47568db6a44b307c65b87790eb20fc42c7922524a1307e93583ed189e243c3af876522b6428c6ed8cb70eae3c7c1c2898b1b9a0e0c56a876d06ea103c20a8a4d17f61d4c5f68f471ae61d643b887791cf22f345c5919907e20fbc60f876f160a0a3477890c10ec2310c7f68f2313623b9c6e189750ba6166c2c7897d150a237451381c7141e264c7ec9081041a083c50f89ad251e3eb473f8def1f3e3a4450d8ded1aca391c50b90851d0a3f4c6b48fcd1bbe45cc8888c57028a36dc8a28f79022647f2773cee7028e0e946564c1f87da434c60f8edd0e8a1bbc3b04c1f996e3c7c207919907de307a923c75d012e491a60fcc4f0ebe1d643b887790b9e172c60f8e671d5a4a543b04c1f983e1de2935c3ed189e1d7c3b28cb70eae3c7c2078a4d17f61d4c5f68cef0eb21dc43bc919907e20fbc86990d1079e173c2e9859b0b1e2a14935876f18ca407460fd031063a0c6460f8d60a03b3b743a286ef0ec140de3b887792532494478a8fed206e4072632d11d1dba1d143778760a4d70e0c56a8a27141e37248408fad121e1d7c8ad90a31bb60e144c58dcd11ba45447ec8dd9132626cc9358a1f1cfe3a446b2908507ba103c20a87710ef239e45c583ed07e20fbc8698ef1244a47d4632820f22ce066c0c3911d031206bc06c80d71b963b7422a8cd11a7a25cc61f89a3206a4a3c4d68c211f3e1d146f78ded1436285c7238fd31d0a3f346b48ddf25661bbc3b051678ef20fbc1f88771081e0f7491291f5041e319451390d1082a243c3af81c522ce307c6db8d95012e405c24c875c983f48fc757516787ba1de49128a0f22b6428c6ed83851316373446e91511fb237644c989b324d6287c73f8e911aca43441c18ad51e6e1dc473c8b8b160a459c04780d901ae36dc61f8e2d183e48fc8a2853b22161d84868915b18861bac4de8f71247a311a8b3c3dd0ef24894778838315aa283c6e490811f5a42141e787711cf22e2c8b38f151a7a30fc7ad9035185231744d189ad1bde286c7238e851ad24acc6ef8fcd1fa6285c4de9278a52b3acc6db4c5d99a231746e551f58ef247d40e34d619ef236da78fccb70ea61de478f84031d9d3c7e65b875905b61dc2743ce870ebd353e25a8d4e996f0fb48698743196e1d842c791ca996f1de465b8f1f1dba358494a8efd080631f48cc83f107de3d448bc83830eda463c8a987f7252a3bf47a78ecd1b3545e678f8edd1ac24a5477e84031c0a46641f791791e9e471c8f58ecf2326326e05e81c6a2f315d43b04cb79ac232dc7a785750ec132de6b08cb71dfa4a5265bc403196e37fc76e8f1e996f0fbc1f8840323ea071c18c8feca3eb061c8fa4d619ac21d8275cceb907d135861f68c4f0ebe13d43b8911509da0fc43bc90d31c761dbc8b3808f05b631dc6bc519987da434c8cc876f1ac21dc43ac8e3b0ec1358616d83ed189e1d7c6b084ed21a646643b78779196e0fc48bc876d0706326c3b08c3b19d21bbc71d849f0e8a1d4c76e91f919b5326e86983ed23321dbc64d91790eda0a4c1c1877921a242c48f9875308063b3a864c75f093243228bcd1990ede45e468e85750ec13476627875f19d330ec6748eaea2f30fb4627875f1ac213b48cc876f196e0fc486991790ec230ec377849f0e8a461468e8edd1dea355c66d51798aea1d82681c75f1a06341c25691d69ac30fb43bc90d323321dbc16d8d6108063b3c3a98e3b0ec135866b083ed17f6) (ReplayFast.packedGroup 6 0x3b966278ee4a033313c80c4d11989e405a801d1d12005416e299852f1b0939467288762983f313c6828c1ea43b416488a921c9d27313c7495207a0b21d84373849f1b09388610e84591c413b067609206a15f49446cc4e9783e63a5a85fc12b196d46ae82c8d8b093e46aa652c17d1949403673c900d0ee146b60c48e009d1b3a3481f513183e643c2871cfed18bd43c608a8c64a513112c9359288a24b04546324c2b989e41646ca8f791856411a88fcc4f121d4166627875e9c8307f463251c783d21d8a661c763198639c292dc42f075a49aa672c76303d23bfc3c78f54a19316843b090c90ede313c3af87630e0e2014672925b238e1d9c0f487651c823acc82c81150442447c3a3912521e2438c8779227226240643b68d8b235943c63b18c4f0ebe1d847208eb321a6471c92d876703d2416408a8221223e1d9467288050e8e44943bc90c90ede402470b90f1217e439c3b690af203216a42bc905aa23f1d8c75990c90ede20148698e290dca447c3b686652012385c3bc90f1217d41668e387670ef208043b3817d205139068e387790ece1dc408a817d1df1471e92891c6a4b71d843b1880521a6496c3ae8e410aea416468881850eca313c3af8761092e1d8c7598ebf1ce6168c9554d118ec63acc6d05059a4a24162720cc4f0ebe1d84869876324b61d7424b8ce5100a1d9c7a28edd02fa39043b88f2d0e8e3acc6888e291ce6385c0ae83e299cb1d84869874119ca3ae486885751b321de2672cc4f0ebe1d8c3b08eb30e8243243b78707100a434c0f981ef08921d9c3b2857520b233943bc87150e323bf42dc90f11bfa4ae480c8ebf1b164a2c857875d0eda010473390052392454c8dd52b98ef2313c3af87610ec633943b78f6b0b46355c82d92b91b16125494590af0eba1db40208ef71cce401495291c91a7a385c7f350c9989e1d7c3b1880521a643243b392390e821d8424f85752032416475c8c3b03de393a91cd0c9100a434c3b08767189e1d7c3b18eb30aea48e482c50c9a192313c3af8763100a360c91f8eaf0ec215d437792430e8e3b748928f3f0ec9490e3b18d830ec2313c3af923f1d5e15d48688127025e201492187711c5618ac70b8e570ef1490e0f98e409b071d8c6c181f31ce63acc3b04d83900a434c627875f1b061d7424c8ebf1d3a365492187650ec21bbc3a385a919cd360e627875f0ec6025c92187650ec21bbc24f8747203216a467350c9989e1d7c3b1880521a643243ae812d0ec21bbc24f90a92032365486692430eca394c3b38d830e8e16a467350e38ebe0134020876d0eba195c8714def9f4a37bc4df8c4313593f6e3af90ff1fb61d7c24c9164a3ab035c3d880daa58b377c9624d459ef23512945cc4f0ebe1d8c6c584970eba025c020928a9f97265479c928e9f7343442ba90289aef1d842848d769ebf3f048518ddb1fb237647ce89b11f4a28847af8995135a49e450e8fb71d2235946e18f991f5a3e7c7b38a191f723a146b48acf1f5e49c495d8fcb1cfb3d7c7cf8f671f9e39f479c8a26a2771dc473c8b8b2275425684a91d51fda1dc416d877924a2080480f87611b5a1d7c2018f3b1af216548de8daf23ea34f40cc837d252947563b8877907e247548df809d18e24944100901f03e63be46c391fb0edd361e8688779080608047648f330eba42ec39087471dba361a84ac771022a0b6c3bc9095229935866388c77011e35e2756c6ef23f61dba6bdcd7b251e3e7c7b38fcf1d59317e0e18c5f038d40767f4901e9edb401c6478f6c98cb494480f5295859210042114cad86fe39a26d9ce4d1c9636ca694c973028e25d2691cd231a524502626cacb189936ce6d9876c9cd739ac3b0526da4da1dda846cd01211947f676e87489b7b1d8c0c58dbc9f1349c47c45255a4aa1dda661c093198532de65b876298f331e43b14cf599ea1dda802d0050eb9469e8d387609b37366c3b14f019e021dda8dcc301237147c68f887629c47388c3b85243a4861d8a95bcc73256d4a4e6e99292a11b34148464c958b3a32527bec77705be3df2888cf3923a545ce70a91bc9ec3484c8908f609f1715e43b0508da11a3e2c3af4ded8ec215e47574f739c3207fc7b9507b95f237e2855d0ab20f61dc294ece471f72289c50b8f39253a49e27c0ccbf1f061db47c08d8ea577376495d8cd29dcf06146d751ff8fd214ea6ccc7670402409a79dc771012e023c16d809d0eba3c5479d8d9923fe1db279dc2d51e75344e6898f44a49f312c9274ef1a3e2490c0c683f51ccd39ae3758e6a9d8b3b143b74cdf8ab2337a756cfc51d1e456c5274e2b8ebe127c68852a995aa37248408fad1b9a3c8c50f8e7f1d22359484289b11f4a286c7238e851ad249c47de8d4322824aa46934e538b3e3252654c75f093e405a85fd0bf19523d4a718c763205647c48698e3aa3ff385c14691ff1c613a5e8e587429b97194c32e9164a427484c3b0505da0ba1d82961c76f160a4b0a7c5c8f721be23d281bc767022a3a8a919c763011e48ca7edc6611fb547c681587c31b6d325664a8762a00b08fc04c9004a1232b345628ae5212141e63bb840307c641e47674c4d95c62b848fb8ac49e3b1dc432d8f1c992b163c64a526b8602112a64acc950eee49ac85692510ef2100c93690231f060df43fb8c4d1dfa49548f88c9a992b1ddc64a87590ee1))) (q (q (ReplayFast.packedGroup 6 0x353c8868ddf0eba48ac6938c4d1e2e2b145bd8efb15ba0cc401d8d2c9d1f49dc7428d69189a45548a8923d1d1e3f1c86c52a79d9a1ddc64a90950ecd464e3b381e922bd3f5e7668777192a1d9c8fe8fd705b6464c10b92b29faf3b343bb8c950ece33ac4de817d131634d43a186eb2282378492c8dc323fa1d247eb9115150e2fb48688e3b0ede2fec3b88b89248623747a28f3f042e3a5c3b28a4d0ef23d1c677914722b6310c81a8d731bb649dc4d891511d0a3e949538fd91ad2288493c8f99143a3eb47db8e911aca49c45678faf1f7a360470e875d1b5a467480d91650b52341c6e29047201a2b246ca9101141e44cc95d86c72589387637591471bb638743bc898b192a2a1c91b916d012e3fd450792bb1f9a377c8f0910d1aa6100c7a851e18d8e349c29d929b05a647826c0c777192a2a1c46e92771d0a35a47ec850d1b021d7450780971fea4aec7e68ddf1a4e46fc94d4fd79d9a1ddc64a876723fa3f5c1108f450b2a49427ebcfd70ee23b343bb8c950ece47f46718765183a1de485582d3207e39747614ce3992a1d9c0f4915e983b3f5c3b88ecd0eee32543b3817d1a6a1d0c37591fd0e92434471d876f206a374c8e5875d1c3a45b486a918f183a459c69f918519c2338c2b1855f226640f47f84c1d992a1d9c3418ec29faf3b343bb8c950ece47f416d9193042e4aca6e9cdad0a1a3afc2d4901aa32732543b38115203949463a18c9523961d9a675c6e50e85465e8688f1f1b0936c66d891969d9b3b3437287429d9b16842cb8ecd19d647f49288f45044223743a48b89137a464c4c587430dd61b7c8a08de124b2370c0bd8181150e38ec582876f17f6289c8a88dd31bb625f44c989b31f4a288473f8fb51f5a472c5f587631e7e1d94526877919de456c62192a71d223f6493b92791aca4a3c7428f9f1ad23d9c9388acf14323ebc7e98fbd1f9a377c6268afd1f76283c88e8fcf16f22dec8078fc5065a0cc47bc917d15f23e9c7cd91451fae02b45c780db1f5200ec60e8c211f92371c55d8f6499d71d0c766859719d6472c6744ceb9d764492674cecd24a22a1c8c98597144e26f44c587430dd61b7c8a08de124b2283c50f8e7f0b4223748a88dd31bb625f44c989b31f4a286c7238fb11aca370c7da8fad022a1d8c8688e3b030205ec714876f051a33a4675875d24922b548428beb0ff22c145fd821703d21d945268f3d22b6310c7428ddf1fb235a4626928f24e23e7c7b38fcf1f8a45f476990ab209638548de8e4b220e3e9a769cb050ede2fec76980ad015634b68a28fa699d704543fc8dad0a1a14ec75d8ceb224a34b40f4904b0eca42ac81a8d611b963ab43bc4ce9822a1dbc716929718de0bec674875d09061db416b92610ef133a63b780971e3643a48ea519382fa3b32662cdaf198947ae21490b51ccd3efe3b08daf1f7d3b3664a87669dc3010c77080d29e9f23747af4f7d9b5e40628bcd1791e6e1fe47be51798eda1b4479b90230eee100c3bc4c7d8e72415a62eceaf0edd3a6669e92211d3130a688a8e40988f05ec1019028a08b1d1440287469b1b384c4028d8ca3933ae48234eb59d6a1d9a6facdf71baa37d2962cfcd15ae4b12807cb7b16f20cac3bc500da01a1de27d3cfa70ef143fe75f8d2121fd332e6658e049e1f010478752478a1a491a6facfa91be931b63b892c918da403a71cce3923913b1e6c58dad1b5e1d743b7828d1d8d37d66fa90451fa93fe63b78daf0dde3fe2959c7790806463281ac72b0e9130fe6d791e699a343441f34ea589063a927bdc7610dca4532760ceb9255643bc7604de3851a378a664c76d08fa17d472450eba046321c1f58d3d244243ac66450598ec63c4c700878f229a1d72632cdad0eb93f8e7f18c64a333062c8cc4d7b83d21d8a75ac1e91d69447e88f8d7b20b1313e6278f7a9ebf447c7af4e7da23e39f27e5d11f1f953f6e6278fdaa577447c95d4ded9bda4162735ce6b20b14a7688f929c9ee73dcc82c4ca9989e32a26e5cc4f1b95437e86f9058a3db47b482c4d4f9a9e4162681cc4f1a053a766278e9c987730ec82c4cc5989e3312743cc4f1d0d49de88f9276a3af313c8eb511da23e447482c4d67a23e359a835d06b20b1334e88f8cd2a35346a482c528fa23e4a3a6ecd11f1bb1376e88f8ddaa5834b0482c52a7a23e4a9a854cc4f215146d662791b4a4a7313c9294e5b9cb64162776cc4f1dd9446e88d9058a2cb313c8b24e89989e3a228b3cc4f23ad405e6279016a323464482c515ba2b641626d1cc4f1b45460e6279182a30b313c8c25127a24e41627b8cf7120b138366278e0ca1c3438482c50ffa1fe4162865cc4f219543be87790589f8f447c7e34e83a23e3a0a7b2d11f1ec939ee88f8e7a9d17447c7454e8fa23e3a3a7d1d11f1f4545367b890589ed73dac82c4d919b22416277bcef720b13afe6278ebe9e333c6482c4ea99d524162758ceb120b13a9675290589d5f3abc82c4e59989e3962736ce6d20b139be6278e6e9b0f125482c4c7189264162827cc4f209d411e6279046a3eb13cc82c4daf893e416279dc49920b136b624b90589caf12cc82c4e2b89d64162921c4ef20b1360e27a90589c9f1fbc82c5239896a4162952c4b120b146ee2679058a00b132c82c528b898a416295cc4db20b137f626e90589dfb134482c4eb9899a4162955c4c720b1) (ReplayFast.packedGroup 6 0x3b2664a8ec9022a3404684902921a21d847578daf1e66471c287876521b636348e490a11b7d3cce8688f32a26334143b891310eca30ac3ae8f3b0ece3ddc74e8d7b1d513a7674e87631b2a43fc0f487451b07434c7aa4f3b9e761dc468287591b063a4c75f90ff1a36410c9224c2b985632543b34c2ba2621d943b88c2b222a360c8c98762985744c43b28f770ec236ec690874521a633927bbc6ef0ec144c675c87611cb21d8a729ce53192a1d9a729ce5322621d8a729c7631a0a1dc40f98ea91a02394c66287609ca732540f987790eca06142148ecb1dfa1d846d7920ca08718448215113a226348472c507d8ec61d8483e8765030a394c3b381e923263ddc88a8ec9185541f675c907c985736bc8cb90a8a16f1d8485b8c950ecd347e64a81eb030a464c7bb9115232e344285bd0b71a3e34846d78c2b0dde3cd43a290450eda434c3bb83832046100c3bc4c2ba16e3ae43b281fd1a02341486f81eb0ec6061476584290ef13e3e3b183ed19c942de85b87629e1f262c95d50c3932626544c590c3251d384e64a876703e6340468281850eca331488a91610ef142de85b8e59192a1d9c0f98d011a0a384c662911522c21de2709d0b71cb232543b381f31b5e1d94709911520314a063b281fd0ef2455c2148c5925024a8a709c76703fa407a906d019222a407a72cc7711b5e36ec37791b51cb244546c18d950ece4834709876503fa07a480f4e138dde36bc70990d30ef240ac100923f1f723612906cd59030a06243b28d8d0eee1de495b8f9da37e34f285bcc95216d41f66d78d051a0241f466250b79b5e411c58190b7150e1d9c3b18115232629345078dc9137a1d946218fc1143e3e647d6908d2146376c8a88d051a1234046628e4f11ba3f646ec8f9d13623e9450d8fb71d2235947d79087201a356494e920d1d0a1fcc2868d691f7e1d749388f0f24922bec4c5876d15aa3eec95d922b1f9a2b246ef8ae11f1d483658190b7150e1d9c3b18115232629345078dc9137a1d946218fc1143e3e647d6908d2146376c8a88d051a1234046628e4f11ba3f646ec8f9d13623e9450d8fb71d2235947d790871ab248346d78c2b201a4a747428d6924e22bec7dd8dcf23ce1db4612924913164aec7e68ddf189a487c57b8b8b1f361a747e18fd5172237447e48af322fa3f1473e8f9308de3fe28f3ca870ece1d8c08a9193149a26f43b28c43141e42348518ddb1bb23e744d88fa514364a747428d691b923f0450f8f991f5a3edc7488d651f5e34046848b03216e403487c8b8b243e377c7e692bb1316057c8fe87789b9f2c0c85b8a870ece1d8c08a9193149a283c4de876518863f0450f908d2146376c8a888dd1fb237647ce89b11f4a286c7db8e911aca4a747428d6924e22bec7dd8dc91f323eb47d790871ab248346808daf1a0a34246158cc5201a1d74787924913161db456a92bb1f9a377c626921f15ee2e2c7cd869f1f863f545c88dd11f922bcc8be8add1f8a2b1473e922b247a373c8f38e4b003a3ee406c81b11c61471e8e38e40a0fb393c8234e8b87da1dda95ecc95204d3f2e855922720a144467e08a1f1b92428c6ed911113623e9450d8fb71f6a3eb47488d651f5e49c47de897d1e623f2c4d69279142e4af49018e8b23ca3d9c83e4fd79fae418e9188744a3771d942a487291d6d36ee6d79018a0f3116c71151f7932626ca6fad0a71be942162f98f6aa5734ae482a4ccb9c7e0cd419c8f1b199e332a927d24f1c6738cc0e64faf9f5e42148fb8acc9d3f080489251fd8ece045477c4e3b8ec23b363b18fd78e8633ae6758fd70eee3b3471486e51c761dbc8fe8771051a0f9c64a811505b648b43bc51fd8ef232546758ecd23fa3fa408a9028a3fb1bac6758fd70eee32547668eb5239647f471d876f1c521b9474f876d1fd2100c761921d1c6a3d448c79079030e1a0c195832d1e6e0e148c1875d025648846dd8e5d07e240aa6ddd18f0d06460c3ae86870d0a1d946aa865b22a6402405380170c5e36ec74a91bb1c5a45c42c5858920c53f5e6758ecd1c761dbc7eb8e17051a0a2c3b8876d0cca40247f4921c9faf33ac7668fd70ee2045483f87789faf3b3471486e519d632542d08fd70b2e0f9c54381e9149a289c50789bd0eca310c7e08a1f1cfe3a446b286df0dd6450446e91512526474c4d88fa51436391c7428d6924e237248408fad159e3ebc7de897d22b63f6494789951e7a377c5658c4d0ff238ec582876f17f63a5c7f4877917d640a490e83bb077a33bc081811502223acc5c490351b1636b43ae927f1d163d9c7e78fc522fa47147d38b7916f6451486b80ad00763b5406b50358ef247f47f490351b964614825903f1c2a34646ff8d5521ad372e8778dcb23c644fc3ae4fd7a3fa3d12675cc950ecd4a9e6ca80971dcb31947724ecd8ec63b343bb8c950ece47f43a192a704423d142ca91caa54f3b343bb8c950ece4a9c2ca8e9720394a9e9538ecd0eee32543b38ceb137a05f44c58fd71a6a1d0c37591411bc249646e191fd1aaa05ec0c08a8717da38ec582876f17f623747a28f3f042e1d9452687791e8e33bc8a3915b188635cc6ed89b124ee25f47d28e85132628846b489ad1f3249e47d68a1d1f6e3a446b29271159e3ebc7de8a0f22a24acc7f28ec308063f6416482df05b60fbc7a892bb0eda2b545c48d531f9a)) (q (ReplayFast.packedGroup 6 0x1dc43b68e2d1c5647d46c18e6b2036361469b854123a23fc4817815b0c4a45c26c1cc950ece1d847dc82010ef134863b187611f1e32543b38fd70e364152720c7630ec232543b390551f1e0fc4720875d1b5a34443b2872b0ef23f5c38d91be9a231d9c3b181e923263d5488a8d951a21390682a8f8f0ec632543b383f119ca1d943b0872b1fae1de438d91be9b1b08043bc4e4f992a1d9c6ac8d3d1c9e1d746c682010ef1393e3b18761192a1d9c7c78dad1c9e1d940f48e41222a3afc6888d211b2a360c7eb4d8da0aa101c7c78763192a1d9c3b08d8d0eca07a40c28ce521a60fbc7eb8edd1e823b2c7618e25190638ca6c6d0551f1e1d8c64a87670ec23ae43958fd721a633946c68e4f0abe3adc87691429c9f3ae482a8ec92032365488a8e4f256d36363b18c950ece1d847c7872b1fae434c6c690ac9f1f1d8c3b08f8f0eca3ae482a83ed192a1d9c0f98d5923ae06240c387792496100c94a8ee2a4970df41ba8d410ef2100c100924a9f1f1de43b19055192a1d9c7c7875d03fa07cc7209115257a0fb477f81850ec23404682842921be3b9282ac763192a1d9c3b090550eca07a40c281fd0ef2309c88a902720b210a48f88ecb247e3bf477283f52502476482c90550ec632543b3876503d207f48f88779085242d43b08c27222a06147658efd1dca0fd43bb9125244e434c3688f511c2a48c48254ee58ec607a47728f54a0b31d8c64a876720aa1d943b08c27222a41649188e3b21a6472282cc763192a1d9c82a876503d207f481390d1030a1ddc82c8fdd20ee1dc28f8c763192a1d9c82a876503fa07a40c2877908523b2c77e8c27222a47c46ca904ea24b1db476f87630ec232543b390550eca309c88a81fd03d244943b891c921a606143bb87511c7611142218e391b1636b4762875ca3931d8c0f48eb31ea941de3b18c950ece41543b281e91d3e1de28eccc9523b21d9a71ccd011a0a10fc90690dfa1be3b2a82ad0550ef13c468ff853b1c5a3c428ebc7631c023c4c6ca878f18ca411a82ac763192a1d9c82a8c27022a475a659cc950ece1d846c692311c75475e3b18761192a415461391150ece07a46808d0523ae36547aa90d319661cac7eb4cb38ec6325482a8767184e44543b88d051a02475c6ca81e9030a3ae475f875d1eaa36dc6598d171cce1ddc1fb8751222a32543b382010eee356471c90ab244e1db483b8fed239138e63b88d011a1238e2613c76703d2390282ac763192a1d9c10087611d721ddc76f876f1ab241542a08549184e36349188ceb0dd6157c2ae855b208e434c7438e1b1b2a4454727902902fa462494b828d0e3214ec8998da725324b2463683072482441434e9102a31332545438a0f137a1d8482a8549184e1ddc6c686eb22821d9c75c855f208e3a1c72788dd04021b9488a902902fa262c5fd8beb1a1234048068b89231244746774c278ec61d8482a8c950ece08043bb8edf0ede340468281f322c2445495e875d0e563a1c8b3855f1b2a309c3b887510e9a434c3828da11ce642ec71b8189026a35746a09109084a322c9444c278ec632543b381f3192a3a7c3b34e399c7240fa95eceb91d7d3b966ca878f1dc9472602180d6a0ab1cac75c87630ec243b482a8c950ece08043bb8edf1a0234148e481f322c24af461391671d7e40646ca8f1f0eba362c6db8da11c0247648ed812b087e11149188f031d8a1db491391171c2a38128e4c763192a2a1c50789bd0ec2310c7e08a1f1b9229347cc8fad1d723adc5138e7f1d2235947d7905721da1d9c1008beb0eee3b7c582876f211a428c6ed8bfb1fae363486987050dca1b7c8a091d312fa26c47d28a1b1c8e3a146b49271239248fc8bc85a111ba45447ec90c3251e3cf46ef8c4d183e44548148c471f7205f40c0901b131636b47cf875d1ece04d40958fcf19823f148be8fa6983f32545438a27141e26f43b08c43211a428c6ed87770e0a363436f914123a626c47d28a1b1c8e3a146b48acb11ba45447ec928f247e3f0450f8dc91f323eb473f8e911aca3ebc9388fbd0dca2fec75c8beb0ece3b7c5828d091a0240346ac8c1f1d7e4064864875d20e615844c584bb1f3e423c7b38dbd1f9e33b47e2853b1c5a3c445c491c519dd47263b1902b1b2a47246d680970eb942de3a78e3a9dbf3b7c3b051dd97f6477276fcedf192a1d9a76fc7631dbe07cc85b8c292152341468087631dbe07cc85b8c29198a061483e919f1b5e365470083f707ea444c835919724f61bb48db51139b5e1d8c76f81f3216e30a480c50b78ec63b7c0f98c951a0a34043b28cc5222a45843bc4edf9dbe1dc485b8bfb222647763aa875123b941f63b18edf0ee2340468281f320fa3644709507d992a07f40f590269c2733143b2519fa33e3b7c709907d222a471c3b187651d72396283ecd051a0233143b281e90ec5384e8cf81f30ec5467e3b18daf1dbe467c61487651d723b2472c8e131e3d467e6828d01198a1d940c28f1f21513b2675c90469dbf32543b387611b5e3b7c76487651d0e467c0f98762a33f44548cf87789d9307f40f591249dbf1d843778c950ece3b7c75c8d210eca1d140fe90d31d9241f46549115238d41f69528ce50eb93b7e3b08c950ece36bc80c90471c9e3fa47644d6d808635b476f50b7a16e32543b382010ef142de85b907d1ca644c47648c950ecd) (ReplayFast.packedGroup 6 0x3f8c6b24eb5992a3ad27b7cf6f1f4d40a664a9028988f359464a8c46a04f32548134ca5994a3592857d0af1ac938867108d649d1b3a346b250f1a1e2359288fd163223d40766b28c9520393d7e8b18f5e9d033a046b24ce599ca35927b9cf731ac93d868b18f609a27325468952a9a2c64aa26cccc951b3140de64a9036a23b458c88e4d67a2c6359a76bcf6f1dad458664a916099df3dbc6774ddfa2c6377a957cf6f255d48d691a8d64a2af455c6b24d339a663592918d2311ac93a8e64a8ea2a417482c6b251e3a3c63592916cc95245936a66d48d649d773aec6b2501f992a407a7a2cc951e893fa67f48d649f8f458c7e34d739ede35ca7abd1631ead3f168b18fc49eeb3dd46b24ef9992a3be2754cea91ac939ae1018d649b0707fc6b24ed983023592885c17b1ac930b60888d649bd3040c6b251c584423592690c1e91ac9367e08a8d649df708746b250c184323592764c2011ac9422664a9028996b32548135021992a4082665cc95203d36360be8d649d4b3a943ae4d1f9aca1d8c6d786ef1a3d34267278fe0a0973a447c1524fa49e412a917c3f10eed378e1f787769dbf10143bb4d69880e1dda742c3ff0eed3a4620087769e430b3c3bb4e3f85921dda67ac4130eed42362018776a54b0dd43bb4ebf870a1dda84ac2d30eed376e16f87769f5b0df43bb52b3a5661dda8f5cc7523d53a6674c87629a8b35143b14ef19de21d8a870d05521c149be64b926e9a23325c6885209a4121dda656c3ab195933ee1868cfa9b6f325c6db51ab9b5a46aa65dccaf19753d667b78f589f6b458c7da8fac9f33458c7cc8faca103458c8408faca147428c6ed4fb1a2c63ec264fd163193d3ece8b18fb2a4cb458c9324d598eaa38ea64bc1f31ac93c6e7f38f1b192e11a28ebcedd0e8d41a66b2876503fe10d40749068a0f3325483c9028a4371d74046921aa0bb36bc82e4f5d9b5a3d727a7c3272065446e8b1877721163f8416980d122363d3a87bd16321ed49be09a926e9a2304ac0c38db69c4b481c3808e5522b9379e6f387769f3b42b47868f9ca3971c1c8b34f6f97d6493c5f652b1a01e4ac267dc3f719f539866d2875ca4bb46f469e50c39bb2430a8b1cc95150d359664a8766a1931d448648e3a9f633ec46b251f79b9a496450f8e7f1f6e289c50d8f391f4a25f48fb525b98ea496a927d24f22c632543b381f30ec536966d2925ca1d30c04874515d8ede49ac180915ca2c71d843b1872122c64454759924f192a1d9c1f6877922c639847b7871b0b2e42bc8e5821d1c1a100c3ae81350e9a3b747a8524fa49e1dc43a8871b1c753b363b08daf0dde3df467385a90e8d458e3b08763192a1d9c8b181f31d99458e64a91630ef1493e3b087791d9a1d8c64a876703e63a7a8c5d0d123153b36390871b1d99462e8c58fb898eb07ac64a87669c9f1d8c3d88c950ece07cc8b051cf85fa473a744cdad1d1137ee68990f5a1a60fb482550e98ede43a487a8f1b00c237ea720c72b20c53e3e3ae8195002e073462b8e94a2bf1d9c0f5915ea0c7418c71d50558ec61d8464a876720aa3e3c7208e4f031231d43b281e903fa319486983ef249e3b747eb524f8ef2100c3b28f41249e3892632c76719ca31946884c758ec63904727818918ea1d8464a876720aa3e3c75c872b1fae434c8eb8d592056425488a82191d7e1d7485d8135254a423479687710ef233d42018fe1067638fc7909064a11b4a945f68763192a2a1c50789bd0ec2310c7e08a1f1b921d9c7208e4f03123e3c75c872b1fae434c8eb81e9149a3e647d6908d2146376c63a8d592056425488a8ebf0eba04b44c58dcd247a3cc46ec90c3136637bc50d8fb71d2235947d7929d1d0a35a47878fcd1bbe04d485d822120aa2fec76f876f1a022f349048d410ef2399c6f18771171248ba952c763192a1d9c3b08f8f0e563f5c38d9054a12b1d8c64a87670ec23e3c3958fd720aa425438d92a4a12b1d8c3b08f8f192a1d9c39590551e5a4252952c7631c82393c0c48c950ece1d847c7872b1fae434c63a8d5920563ae49528ebf0eba04d485d90551dbe1dbc9048d41074a34245c48d8d0ef21d8c64a87670ec23e3c3958fd721a6415476f840319963f82684cedf0ec639047278189192a1d9c3b08f8f0e563f5c8698c751ab240ac75c92a51d7e1d7409a90bb20aa48246a08bcd17da2a1c8eb81e9149a283c4de8c431f82287c84690a31bb604b44c58dcd247a3cc46ec90c3136637bc50d8fb71d22359494e8e851ad23c3c7e68ddf1b923e647d68faf247e2fec6848d01201a4b0c65a84030402422465f8fb90eda3fbc89991bc9ab335646ca922118ca3b22952cc950ec21d9c9528fb904021de2952c763192a1d9c82a90950ec632545438a0f137a1d846218fc1143e37243b38e411c9e06247c78eb90e563f5c86991d703d229347cc8fad211a428c6ed902b254a1d74096898b1b9a48f47988dd9218626cc6f78a1b1f6e3a446b28faf253a3a146b492711f7a3c3c7e68ddf159604d485d923f1ab243045fd90551dbe2c146848d01201a3cb49218bcd11ba358477d8d9f1cfa0b6c7168fc5171234848e28bed23ba37a43a391791ae61bac29d9133185a3aec8858ed8a54b1d8c7208e4f031232543b387611f1e1cac7eb90d3205648fc82a8d591b5a3b249528d611fda42ac16d82df01b6)))) (q (q (ReplayFast.packedGroup 6 0x25f44c989ad24f228747db8c9f1f5e49dc9328c971d0a1d5491890191ee21d747fb8ad523162e245e691dd17f63d1c6b98779245e378c94d8a0f1ebe4aec8b5923d1f9a3c066ef8f889fef463404b8c970ec248c469087651bb6477c7fb90d3033a44547d391ab234540663bc90191bb6425c7805019a3162e2464b8e850eaa47745fd8f471ae61de46908a4d137a1d843b28c431f82370c72b898b22b6428c6e689b11f4a28847cc918d11ba1db456a901922ce341c6ab9203201a45448418fd91bb2264c4d69279143a3edc64f8acd15ca3ef48608f3924ee4a3c9328f9f23ca3d9c6ef8a191f9a283c6ba50c1a1821de43b08d210eca310c8ad89bd231a237472b898b24ba423471a90bd1a52283c6b351679cae463446e8c971a421de4742918b1712406488a91dd0ec21d94621915b149a26f44c58e8922ce41548a891bf1a7e4a6c6708a0f22c140663b08ec91f71337e3b28f6b22ce34fc66f9018a3171de46cf918b21a23be28c5c76124623a143aa918b0eda463434f8eb31aca38b434c92351a421d948288f37200247e4146876f1efa42147df51f98ef246fc3bc8fdf192e3a148c6869f0ec248c47598d9f1dd21de4690876521a634243b792611af141466908765192e1d849188d771ee21db48c68eb31aca38b46cf8ee901b21de482891f921a648bc0ce8fa71a121ca48d1876f1fe2362c1469261220634f4624904ca31746346cf87790ec2492484b91c10526462a742c76124621de48c687711b3e3ba4742876d24921d747fe914d21a2425c149922d07c93a166908a4d137a1d843b28c431f82370c72b898b22b6428c6e689b11f4a28847cc8771141e47dc64f8faf143646347748d9f192e48c45fd8f471ae61de446e8e8521a648bc0cf8e4122a2359406c8fd91bb24aec94e8fb31f9a377c75f8cef191e492484b824f2382462e3ae918b2299323e56592711f7a1dc473c8b8b15aa3aac8f28d3f157635446478f151a7a43ec76d4ebf8ee23afc3bc4e858ee23f7c3bc4edf8eda3ba491a90d51ffd3dd6146912d1ee949768df908d24b93dd67ba8770a41335049048edf21a61d1476e8fe91ea1418e83187791dba3a148544e699f5a0eac734518da31a1d846278779211a3bb479790d31f4d3bb63bc908d189e3b248c687610ee2418c77690d30eba3f8481180d120520f3c9059065193a3214910859524a9463676e8fe90ef2423471a8f51030e46342ca90b2a31b3fa476e8779211a38d47a8918d0ee21d84776875d195638146ff9029079e482c1e983c918f6434c9218fe70b2a438a8c6cfe91dba1de48468d9f1df23ba48c651279f5a39a275fcee91e020f7c64a4e579cae1de46c68c949caf1d843b887791cae36346cc4e579cae3a2c8698ebf1bc6067c0ce8e3b246235646c68779224e1d740208ca51d2a1dbc6d7905a9d2b3a546308d7ea24f38ec9188dad20b5395e75f9023211a1de26ddd2a320d145966d691649d9f168476750a98ef234846c18d171ea1490e3b89243189e418c76e8e3b24621d8c3bc90a91b76395c68487651a42360c8938c629d9f376c7674d099b5e1d148d1d1a319cd457e7d991b11bbe4ac2767c779212e42347674c75a47a3d7a8d1c5a92031352e6a59046a36b1d846d78d4b236945a66e691692345313e2d087631d16313c3b28c751eaa03348af51619b2e3d7a627c5a1189d3ff62bc914c9973414465c8ffc989f1de462791611a11313e3b09161189e43146c58dad1b5e1d743b78f211ad2366c3b18d37197e08d484b9137051638f464383eb20a631e465e8c7e9a6f1dc48b090c51b5e35a43b18d370a9214fc2a092431a06366c6d6875d0eda12247f890550982413c77b8d3f1aaa42b491091ad1a793bde3b686671b5e1dbc6c38d8b22c2355c77b9039200236c470b8f0d1c7a34f26b4cc970ec53c867908c970ec53c868b090c51b5e1dbc6cd8dad0eba1d8c7908d691a7a48840c48e009ad31dc48b092431ad23e026cdcc4f1b353c8667d8f2125821db2862c7710982490c80b4d9b8ede49ac2138778a2c31d8c2d08e8a9a6f34dc62787631d16458466591151b36431491f905f250e406c39d8dad0eba04b409581350f1e38040c590571d724a2c9558dfd0dca4b1c6d6875d1b161dbc7458e0f1ff60a34763901122ba43ac66792a51a814b1e3729231189e1dc4963903f2012385c67c919123fe3cdc1f58e670ef143168b08ccb0ec63a2c8624d9b8ec63a2c6cd87631d1634dc91f901b1b5a33943ae51618ec6458477d91931c3234dc62790cb24861dc4728923f20be406c39d92b89ca338643b18e8b1ce23c4c7288c4520923b743bc844b1c9e473c640904b1a79432e8b08e190ec63a2c62790cb219a39c47898e51188a41248548edd0ede1de49448e912096321c64283cf2061432e3b18e8b22c248fc8ec873b219641248cc875c9a6f43446cc8778a2c33fa465a4c6998d21dba7bacee91ee9313e3b18c97189e43446cc8778989f38a48a6875d192e110c8f68c4f222a45843bc4e8f8df61bd46a151fd875a1dbc68f87609acb367c77480d2a0c7418c6b24dcb9b9635927e5cfcb1ac939067208d649d3f3a7c6b24c95992a47f28b1d1631d1d483664a920ca223458c8884c65992a31927d3d0631ac93f5e7eb8d649e233c446b24dfb992a37ea8afcc9522bd464e64a91929fc7) (q (ReplayFast.packedGroup 6 0x3ba434f8eb31a121dbc14692611af1342e7fb876d1d0a434c6858d0d1fbe2e245c58d9f1dd245d476f4fdfa1a61de47ef8e851a1a325c3858d0f1a16449c7fb876d1a421d943b08bfb0ee2494c7f08cef23ba15e43678f1d1e5a3fcc31690411aee33547158d4b1d1e33f475852538eda1d846d792530c4e339c71591f520053f8664b87611fee1db43b88d21149a1d948ad90a3137a395c4c58a0f23ee327c621918d11ba3f8479c9277186a3ecc9388fcd1bbe31347e08dc31b9a26c47d28a211f323ebc7428d0f1a1a3d7404b877921a6379c68591271aaa33fc3b78b0525623c5c73491511cfa445485f920f194e2f347f686cf19e1329e88a8fe11e7234843b2915b231a23747428a4d137a1d846218fc11b86395c4c590a31b9a26c47d28a211f32283c8fb8c9f1f5e49dc61a8fb31f9a377c3bc90d31bce355478b8d0d1a163fdc3b68c9717f63d1c6b98ca716f61a447f791791ffd39f66218fc11b86456c8518dcd13623e945108f9923ee327c7d78bfb1b1e3a2491e8e7d1f8a45f485d92af22424822893cff70eda3a146aa87791a4229344de87610eca310c7e08dc31cae262c8ad90a31b9a26c47d28a211f32325c5fd918d11ba38a437292310dbe1bac3778cef1c7645043b790d3141e3f846858d0f1a1a49dc6f391f7186a499464f8fcd1f5e377c7ae91271eea44548e28d9f20122e2470b92b107ce42fc7334f759eea1d8464b86ef1a4229343b2915b214626f472b898b246238ec50791f7193e310c8c688dd0dbe1bac8a0927724ca3f8461a8fcd1bbe3f046e18dcd13623e945108f991f5e434c8bc87791bce3a146868d0f1a162fec3728cef1fee1db46aa8d0119fe3d1c6b98edf17123c5c82385610ac63fbc8995047937a1d84621915b141e1b7c375914124ee49948a8876d1cde411c71591f5200a3d345bd86911fde3ffa7a6d15b214626f48fb8c9f24e2313457e8acb0ec2310c7e08dc31b9a26c47d28a211f323ebc7de86e51ebe349c7a6923d0ae646727aec75d0a1a3d727bacd21149a26f43b0876518863f046e18e571316456c8518dcd13623e945108f99192e48c471d8a0f23ee327c7d7918d11ba3f8461a877921a6379c36f86eb228249dc3778b050ede2fec3728cef1d0a35543b88b8b1eea367c7748e791e5e023c6238e2321ee41e406c83231db245da7fbc761192e3fdc9188e3b21a6477a7fbce851a421d943b08c9723be434c0cf819d1c763e9c8d58d4b1fee48e43ae4e858ef2423464b8761231a3a1471d90d31e5e1dc465f8e35171249b46908765188626f472b898b11ba456c7f08f3924ee283c61a8fb3149a3f346ef8acb214647dc64f92711f82370c6e689b11f4a28847cc8faf0ef2379c94d8187192e1d843bc918d1d0a38ec8698de71a4229344de876518863f046e18e571316456c8518dcd13623e945108f99141e47dc64f8faf11ba3f8479c9277186a3ecc9388fcd1bbe2b2c65f926d1e5e1dc45c4876d1c6a4a6c7648f8322f2315c0e680bd018240ac85d8fb9247e3e143ae529b8ef23b2482a929b17f63d1c6b98f51217a3b7469e8f2d1aa24a3262bc7791d9241548c6926d192e3a1471d90d31e5e1dc494d8761197e1db45c48ad5204634843b28c43137a395c4c588dd22b63f8479c9277141e30d47d98bfb1e8e35cc5268c5718c240ac7598097243a1d746e383df222245927f0c77921a6379c8468ec91fc2408c92e8fad217a49540c38c9a9d0b1de43b08d210eca310c8ad89bd192e463446e8e57131648c4742875523ba2f348c58b8920323dc43ae8ff715aa4aac8df908d253638d48de850f22b2283c6b351bd8ef23b248c6908d237a38d48df8c9717f63d1c6b989bd0ec2348446e8e5713163abc5078a4d144e1d94621915b214637344d88fa522a23f6486189ad24f2287472392651f82370c5108f991cfe327c7d7911d1e7a34a478052ab941e4aac8b38d21149a26f43b0876518863f046e18e571316456c8518dcd13623e945108f991e7225f44c989ad24f228747db8c9f1f5e463446e927724ca49c47de8c971d0a1d5491890191ee21d747fb876d1aee462c5c491dd17f63d1c6b98779186a3f346ef8acb1d56349c7b58fbf23763fc4704913321aa425471f915118ea3c5a955ce850ef246fc94d51679a4229344de87610eca310c7e08dc31cae262c8ad90a31b9a26c47d28a211f323ce44be8993135a49e450e8fb7193e3ebc8c688dd24ee49949388fbd192e3a143aa923120323dc43ae8ff723162e245fd8f471ae61de488a8a0f186a3f346ef91671efa3efc955900d1a4d459e6908a4d0ec21d9462189bd1cae262c8c688dd22b63ce493b92651f82428c6e689b11f4a28844be8993135a49e450e8fb7193e459c5078c351f9a377c8698dc31f323ebc64b8e85246240647b8875d23162e248ee87790ede39a488d91bf253530d68518f3912fa264c4d69279142e30d46695167941e325c7428761222a48c469087651a121dbc80c8f710eba3ce48a891671cd226f46218e571316456c8c688dd1fb229347e08dc3214637344d88fa514423e644be8993135a49e450e8fb7193e3ebc93b926523162e248ee877925763f346ef911b237e4a6a88dcde722364b0c8b5920ea2cf34843b2915b231a23747ec8a4d137a1d846218fc11b86395c4c590a31b9a26c47d28a211f32) (ReplayFast.packedGroup 6 0x455c50787651cae262c6f0915b214625f44c989b31bde286c723926523ee327c9388f3d1bbe313457e8fbb1a260eb48c691df15aa39dc5e68c431bce2e243b891bf1d0a2374225926b25123de48a8819318a2312c7388fd9251e3e7c7b38fcf1f8a45f457c8f9b1b8e429c6ea8fa9171e37cc8528aed224209ac9078fad1c6a11641f54dc7949a1d94621915b1fb24a3c7cf8f671f9e3f147e88fc72406371c74480211cd93e7668983ad231a477c56a8e771bce283c8ab8e8511ba395c4c5875d012e49bc7388c5b1f3936be68983ad231a477c56a8e7722ae283c72b898b1bc2456c851897d132626cc6f78a1b1c8e49948fb8c9f24e2313457e8c431d0a375c6f38771237e237431386ef1d5e36bc6738ea71b52150466191e31d663fc462d8ec1213e1d749378f9da41e3e747338f5698d31d943b8876f0c4e1bbc7578daf19ce3a9c6d485770ae631a42a3854123c6337c7f8928b1d82332474d877c9eaf112c5e689bd17124484944915115ee48f46fc8fc71eae429456e8af31bee37547d48b8f1be62c1413b8cd11d5d37ce5c48df3171a44646b78f591e8d4ab67428dd71bce062c3b88d13237e395c2bc92ad240e1d743b7809724de39c462d8f731fc63c647ce9115251246046c751f7a2b6428c7db91f7143e26fc6218d88996f379c7ce842718b632da791ca0f1b92455c6c18a4d2102395c4c58f391bc21d946218f23143e39fc64f8faf22b6428c4be8993136637bc50d8e4724ca49c47de918d237e1dc48ef8ad51d0a375c5c488dd1e7a377c6268acb15fa45447ec928f1f3e3d9c7e78fc522fa49f457c8b7916f637e422d868324da408c8b18f3709063a246d491329a27344c76487789a27344c3ae8e85231a025c7388135025648fc4de8761141e37248df915711ba395c4c58cb5199643446f48c2d1b3e3abc3b88b890ede2c1488590c71caa47648eb91dd0ef2379c733920f24aa357c90983a52242484479c8fc11bc2287c4d88e7f1f4a3ed450d8e471f623ebc6c38433206641b412f8c6b04ca3a643bd9095047e00ec06b8c23200d361e3b08d851b0e31c44de898b0eca29348ad853f23de30d423e92bf21ed431e3bc8a0f1cae262c742918d1a261d743b086df0dd645046f080971ce204ac09a90c71e46287c6e491571cfe3ed44de89b11f4a286c7238fb11f5e48c47a286e51996367c91f8cb521a23abc582876f17122fec46e8de7241e10cc21891210eca293492e908722b6499461a915124e23f347ec8afb1bbe4a3c7dd8c4d1ec233ba689d1bf1d0a463472b84830ec2375c6d691a71a261dc475d8cb51d5243447068eb31c5248c47a2918f1b46460c8048d570ef2385c92a91331e6e489481151d7a3ae3d12689cd9f1d76332a7cec425241d4976764925ca37f477c3b64c919922035a8abc77922ae46fc3b65157a11a47028dfc7611d0a463474f8ec91b3242348df8765030a491c71a91571f3a434c6898fd724623b7470291d91e820edc95151578ee23a147548eb322ae36dc62c924ca37f1d847428ec91d3e1dc47548d9921a242345138e571d6646fc7458dd720463cdc89984830eba3444926ce8b1c6a493490751bfa31a1d847428e9f0ee23b247548eb319963664868908d237e38d47ce90d31a2635547eb92311aae3b746e98d09256637fc7028f510eba1dbc06780c107a60f247c792189f3b1d847428d9921a23b248468a271cae375c8118eaf1e6e0f3c1ee83d92266120c3ae8f9d1e363f9c65084689aab3a1474f87711d923aa4744875d1d6636647eb8edd1b253a168c688dd1cae262c64b8d2117f61d844de8765149a456c62190a31f8237346e189b11f4a28847cc87791e8e35cc7428d551fee1db456a91271a1638ec7d38edd0e5234348e6914124ee25f44c989ad24f249947748a1d0ee23edc6ac8d4f193e1d747d79271012e3ef488f8a27211642347648e351bfe3d447028d5322d6061c1de8d431f4648ac50c8ac91cf62b847e68ddf1a4e2b145bd900f22aa2b7434983311fda34240e6876f160a05147c792af007e451288fca0f192e342c71d8ee90ee247747428ff70eda353c6ac8d21149a1d843b28c43137a395c4c5918d11ba456c7d38729224e47348a0927724ca428c4be89931a1a2b546aa8bfb1e8e35cc3bc8f3d1bbe447c9548e3f1da1447e93b92651f82428c6e689b11f4a28844be8993135a49e450e8fb7193e49c46268afd1b863e647d78fbd1cea48f47af911f22c645f483d4ed1992e342c71d8ee90ee247746ac8d21149a1d843b28c43137a395c4c5918d11ba456c7d387291d0a3fdc3b69127239a450493b92651a1a35545fd8f471ae61de47688e912553455452689bd0ec21d946218fc11b86456c8518dcd13623e945108f99228225f44c989ad24f228747db8c9f1f5e3cf49548ddf1a56142482e8f169da31de47428d5522aa348452689bd0ec21d946218fc11b86395c4c5915b214637344d88fa514423e6464b8d0b1f4e1ca47fb876d224e47348a0897d132626b493c8a1d1f6e327c7d78ee90ee235645e6918d11ba49dc9328d0d15aa2fec7a38d731da2283c79e92a91bbe34ac6a9850920ba3e22774d18d1dd2367c64b87611a163e9c76e8e851aaa1de48468ec91ac239128e6c6cb0a1e4732686cc971a1638ec8938e851aaa1de469087610eca46345c48b8b1b3e))) (q (q (ReplayFast.packedGroup 6 0x48f47af898b1b1a46a4830921b1ea53be63b88d9f0ef2434477c513b8ee2367c3bc913b21a23be289dc771237e1de4690901f149a283c6e490b70ec2310c4de8fc1143e3e648ad90a3208a38ec382914123a626c47d28a1b1f6e327c7d790370eda2b5446e8e7917162fec89d898b24ee49947568d7722a2350c7ec922b1e1e2b247e68ae11bbe42446774ead8ee246fc3bc8d21203e29345078dc91b3e42dc3b08c43137a3f0450f8f9922b6428c8228e3b0e0a45048e989b11f4a286c7db8c9f1f5e237481b876d0da244ec4c5927724ca2b5473c8b8b17f63ab473a8fd91e1e3f346ef8c4d18ee48ac8488cee98ef31dc3b087791c1236b48ce875d2532369c788513b9b3e1de46c68ef8a16f41148df90370eda1b443b88d9f0ef234843a790b721a61c143b085790dca3dc46bb875d1a86025c89d91a9008240ac8ea8c4b23f61dbc6f686291e1214c467b513b8ee246fc3bc8d21203e293450790370eda411485b8761188626f47e08a1f22b6428c382914123a626c47d28a1b1f6e327c46e86e522a23f644be929d24ca49c456a85791aee350c9158ac915c22bf46e48f9921064a3c73c8b8b17f6262c7878f9f1f9a3d9c6ef8ac521222b7457c8df90b2e289c7e78fc51fa244ec6b98f46a08b348439491bf0ec21b7c8224f559f163dea81bc7710ef2367c924875d05ae1d847648d611f723ab47b84d218ef21d9469090370ee1407e81b87789a431d943b08d83a37e1d4471d90d30ef2360c690901f1ea946762cb91bea2c333844c591609b5b1d846d6919d22993b3e7678c989cab1d846c58e550dd6398a80fceb3222a407a8dfc779237e3a2c8698e3b1d0a1d847eb92311ab245346d690d120423ad488a91a30ec935668df90d31d161d845fd8d5919de395c4c58fe91cb6428c6e689bd24b2370c7eb8edd18ee31cc6f1922f22ae3a1480e91151bd230b46cf8b891b323ce44be899313663e945108e7f1f6a3ecc87b8ddb22f6425c868910b1df645ac798928f1f5649e450e8e471f623ebc8c68765149e381c7cf8f6714323f4c7e68ddf1e2e30ec6dd8f7ca31b395c4c58fe91cb6428c6e689bd24b23ce44be899313663e945108dc322ae39fc7da8fab24f228747238fb11f5e46fc74590d31c761d84918918d11ba310c6848a0f186a457a84bcd59203a36647d990f7212e470488a91bf1d16434c71d876124623a1465a8eb51c421d94684876e9f6740746cc8f39137a1d847f48e5b231a237472b898b1f663ad43b28a4d188649dc9324fb3937a395c4c58fe91cb6428c6e6901d1b323ce44be899313663e946168de9237e434c74587611fae3b746f1915722163bec8b58f31251e3eac93c8a1d1c8e3ecc7e98a0f142d36668df90d31d161d847eb8edd1bc63a147648d99211a4acc7a88e05018232ac62f50f7a31a40746cf8b89185a37a488a91bf21a63a2c3b08bfb1ab233bc72b898b1fd2396c8518dcd137a49646e18fd71dba38ec9188de322ae237479c897d132626cc7d28a211cfe3ed487b8a4f149a310c6848d831d6a49dc8858fb122d63ebc9588a0f1e62377c61a928f236143de72b898b1fd2396c8518dcd137a496479c897d132626cc7d28a211b86455c73f8fb5231a40746cf8b89185a37a48df90d31d161d845fd8d5919de3d1c6b98fd71dba403c63b8c731bc648bc46e8c9f1f5e43dc3b28d831d6a4344885916b1e624a3c69d8fab1bd6377c7e68fd314323d9c8a88e829a7749c47de87611e2e349c7578c3b1a7638228b5d16b24fe399c7a750f79316396c8518dcd137a496479c897d132626cc7d28a211b8639fc7da8c9f1f5e367c5c491150ec22fec6778e3b2462403c6218d0924ee1dbc582910721ee283c61a501d9d0a40726acd1bf1d16434c7428d591d3e1dc27f4d1bf1d16434c71d8de3245e3a143b08fd724621de476e8fe90eca360c75a8d331e0e43447598f710eba345c8318c8b254634f48ec923f24653fa6742901d0ec246fc74590d31c7648c47eb8e85222a468c7598dad0eba3fa43bc8e851b313fa676e8fe91b2546fe8df90ad1a2649743bc4d139a263a143bc8ec91b32109c7f251bf9d0a46fc79781bf21e146fe3b891bf22663a146f08ea9199632d41ef8fcb1b1d44ce899875d1cae46347428de1196a45d4738923f1c02316c8688d131c7e44f465c8e2d1922035c62591b91a7a33ec757876ea37346e4757876e9c7f37848ba91330ef23a1466580cf1c7e42543ae8d13196a4344738923f1c52442c9378e0118b637a49268cb71cce33d41f58c5d08963d2c94451339cae3a148df8de1196a45d4738923f0ec243442418dad227a44cc84a8e3f0d961b1c3bc87611d0a32d4868920d2036398c7c8876520d235128bace851bc232d48688ccb237e395c04b80cb0eba45d424191331bae1d826f0c7611d0a378470080970eba36546d690171d0a380404b875d1b5a36548df8f13247e3a943b784831a26395c88a8ea722663cdc3638c871ef2496c3b2919d1ee137866f087789c5338a48f68d84992338fc6488f829d633ac4679905e9bc31d846c18a4d22ae283c3b28e5713163ce46f0915b214625f44c989b31bde286c723926523ee327c938818b1c32344c8df8e851bae310c4de8f3d1bbe313457e92ad23be3dcc6928f23240a31a46d78b051f3a39dc228926d1c6a32da73bcd83149a) (ReplayFast.packedGroup 6 0x11046eb8e711c023abc6578cbb18b635046ae84091b5a39547b48e8099f71d743b78e9f0ee241146278c97237e42ac33280d719f61db4145823522ba3db472f510ba08a1de464b910b1cd6409a74fd0450ef2325c74f5045a08a46fc80f87711d9e367c46e8779203e1dc4751876522b6293473c8b8b208a42ac5078bfb237e1d844de8c431c7620143a7923119de32cc7eb90370eda195c86a8e2f22a235448fd876f202a3f6c8da8e0b22c138ee8df8e3b0e32411280fd045237e1d4438c8e3aa08b41148df901f0ea238ec38290d31a421de42d08ec921463dec88a8e2b1f163d5490e87610eba3cb4372809721763b746bb90711d4240cc7028ded07b60f847f38d6d0eda18b47f986f91a5e4004296847d1d62469a6f6c7610dca37b4315923f0a5a1c0c7188d2f037243947244f7b8ec246fc80f87511d1a428c8228d210b421de476490551c761c1c38290d30af23cb43728eb31ef63b3476e8d7723ae41c43ae876f1aba42ec75091371cde34fc6c58d511eb638141928e5d065a0cbc19590e7201208fc6d9876d1dc2369402191ab185a471465780d7200e45fc6a081c10a960e948368d4d18623d2289bc68320653a863bc8ea11fe60f441e58e67226e1db2851d1bf0b2e289c5078d2122b6428c2d088dd22a23f648618dd922d226cc6f78a1b1c8e1de480f87511c761c1c38290d31b922fec3b089bd1b06310c79e8cd724b229346ef9141143e42049328c4d251e39fc64f8faf24e23ef457e90b7188e4324766898b160a33bc7cf8fbb1ece3f3c7e2917d15f23dbc6839203201a3f446b38df517122b546cf829324913dbe80f8d210ef246fc2cb87511d9a1dbc5138a0f22b6428c2d088dd22a23f648618dd922d226cc6f78a1b1c8e38ec38387611b06293493289bd24b2287c73f8c9f24e22c1479e8ddf189a2fec6e490811f5e310c3828cd722824a3c864898b1f3e3d9c7e78fc522fa3dbc5768aef04d20974890910715f22bf47dd8cef1d663ef482a90d3239634fc7448ce11aa21d746cb90bb1f8e37d456a8d6d1c9a010c8d98cad185a035c6ce910b1e91311e8df8597144e283c690915b2146168446e91511fb2430c6ec9169136637bc50d8e47203e1d4471d87070ef23b243b08d83149a49944de8f3d1bbe313492c8a1f1cfe327c9388afd1b9242047d78fbd0e0a335c8a0928f1596310c82a8bfb222a48746238d8d1db2262c7cf8f671f9e3f148be8af91bf23ee434a8b8919de3b5c93e8c6f16f20cc4341832f22ca1d7493f8d6d1f8e2b546fa4fb98ef246fc7648761222a3ee4690901f0ea2335c71d87071b06415438290f91ed634fc6988e371a8635dc2c18c7c9a63348480f91bf0ea238ec2cb87791d9242dc3b08d3115aa289c507915b2146168446e91511fb2430c6ec9169136637bc50d8e471b06293493289bd1e7a377c6269259143e39fc64f927115fa310c3828cd722824a3c90e8d8d13163e7c7b38fcf1f8a45f457c8df91b9242047d78fbd17f648ac7e88df519dd43e6690901f237e1d4471d85970ef23b2485b87611a622b545138a0f22b6428c2d088dd22a23f648618dd922d226cc6f78a1b1c8e360c5269265137a3cf46ef8c4d24b2287c73f8c9f24e22bf4621870519ae4504947921d1b1a262c7cf8f671f9e3f148be8af91bf237248408faf1f7a2fec9018fd11bea33ba698cb7b237e407c3a88e3b0e0e1de42cb8ec90ec2360c50789bd1a42456c2d088dd18861c1466b9141243a36344c59115216e434c5fd8d3124922e246b38ceea49346fc82a85a124921d748b290f91aae498285bd1bf0b2e289c5078d2122b6428c2d088dd22a23f648618dd922d226cc6f78a1b1c8e407c3a88e3b0e0e1de476487611b06293493289bd1e7a377c6269259143e39fc64f927115fa37248408faf0e0a335c8a0928f1596310c5fd876d15ae42dc88a921d1f7236344c58f9f1ece3f3c7e2917d15f237e48078b7b1b8a33ba930d1bf0b421de416b92611ac23de46bc912d220937168be8fbd0ec246fc82a85a10ef237d493e8fd1171249243ae91651b8a36b2807ca2722b6428c46e91511fb2430c6ec9169136637bc50d8e47149a499479e8ddf189a496450f8e7f193e49c457e8c43251e3b2490e8d8d13163e7c7b38fcf1f8a45f457c8df9222a37248408faf1f7a2fec34a8b8919de359c6fa900f201a3f1c6b6914aa16f2b5c3b691bf0b2e289c5078d2122b6428c2d088dd22a23f648618dd922d226cc6f78a1b1c8e407c3a88e3b0e0e1de476487611b06293493289bd1e7a377c6269259143e39fc64f927115fa37248408faf1f7a1c1466b9141251e2b2c62190d317f646cc8648ecd1d66262c3b78b051f3e3eec7b38fcf1f8a45f457c8cef1ede42dc6fa8aef15da32548448fd104d22e246f48c2d1dae3cac88283bd04de0f9a85bced922162be457e8fbb15ae1db47de8cef1ede37d45778aed1fa209741348f491e5637a487250458ff246fa80fd1bf0b421dc43bc8d21203e293473c8b8b22b6428c5078dc917f6237481b876d15aa411485b8761137a310c7e08a1f1f3244ec9188f4719de35cc8a88fd91bb23be47b88d232456474c84189b11f4a286c7db929d193e49949388fbd1a4e377c7e68f0f1b1a32527b8c7711b3e1de47b88761188626f473c8b8b22b6283c7048c3f21721dbc6ad91fb051a)) (q (ReplayFast.packedGroup 4 0x42bc3b090551db2442c87791651efa4a9c3ae876f0086035c8748fec98cb46fc74f87711c2e19943b6865d0ca638a43bc9045192e3b24754876120aa319487791651d66372c7be875d1b16010c67d4c658ec231943b24e178ef2411464b8e9f0ee246fc7648ea91c2e1d448044e179c2e38a43bc9045192e3a7c3b891bf1d923aa4857876121a23a341ef83d50eb6439c380876d207e375c7868e251ffa3934730503f8ef246fc2cb8ec90ff2411481f917321e93a3670b8e8ca07f41141fb8779192e3a7c3b891bf1d923aa43fc903f21ea454c70a90649c531de48228c97215e1d848688e29075a0e8c1d491fd248e1dbc3b281871c063efa746c779208a325c74f87711d923aa4857876121a23acc7468e051c52110c6eb4e8d8ef2411464b8e9f0ee246fc7648ea9215e1d8475987511d1a43443fc8ef11bf639c47008c5b1cce49bc3ae8e89229a34543a0924e9bf73a7c3b891bf0ea21de48228c97189e165c7648ea91d1a1fe41fb8dfb087e435c70a8dfe9de31de48228c971d3e1dc47648ea90ec23acc3b28c651de20fd48f54e058ef241141f58e05085232bc3b24e059d3e1dc48df87510ef2411464b8ec9215e1d8486887f91c0a385420590f51bae3c3475792890edd32be3bc9045192e46fc857876121a2165c2128427087e) (ReplayFast.packedGroup 2 0x7631d3e1dc48228779192e46fc2cb90551d921d847148e170ca6199432e92290eda354463283f721561d942148d1f030a3b9c870876f1d960c041458ca323364832855d04518ca0fdc8df8e9f0ee2385c332876d0cba194c8558e290ef2325c6278ec91d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000010000000121002000000000100020000000000000180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000010000000121002000000000100020000000000000180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x6000000010000000121002000000000100020000000000000180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 113, 128, 169, 180, 185, 188, 220, 253, 254] 0x6000000010000000121002000000000100020000000000000180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
