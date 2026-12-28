import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1298a2)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1318b2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd1d9c244)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x140850)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf8dea25a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13c8c8)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16629c51883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13a844)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13e675282)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f73ec)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe3dc024e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xecdd2254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c5d89b)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13583a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe0dba372)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15623445883) (leaf 0x141e7c284)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcdd94242)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5388)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1468dc)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x11a804)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4581300)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d653278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b268)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x146685286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x142854)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x130830)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x128820)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14ce92522)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb7d68236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x109e0c264)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124818)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc7d8830e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e8cc)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2043e)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b514)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5a034)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12964b276)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x122814)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x150e9a28c)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x139e6c280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7506a)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f2fc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12c651278)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f677282)) (leaf 0x2023c4768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe45c124e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14c691520)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb6d66234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11361f26a)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a512)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x10d197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb224a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d284)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x118e2a26c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc638a)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x14fe9828c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12a824)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x11f80e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13d84a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec4e89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c268)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x144858)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbdd742e6)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14167b284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x101dfc260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x121892)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x122e3e272)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114621440)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x149e8c516)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5d03a)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x101153) (leaf 0xf7de825a)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x10416f) (leaf 0x12a64d276)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c629451883) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x143856)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e003fe)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd0d9a244)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc838e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1478de)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105603262)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1408d0)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x12be50278)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110619430)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x145683504)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13ee76282)) (leaf 0x2023c4768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xffdf825e)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14c69128a)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xed5d3254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6565234)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139842)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220430841) (leaf 0x13be70280)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1358ba)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x12781e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xce595242)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14f69728c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12de54278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11161b434)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x146685508)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1428d4)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x121812)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c678cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1288a0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c416)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x124898)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13d673282)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc8589310)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x5b036)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf75e725a)) (leaf 0x3943a86d0cc1963084504a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10116f) (leaf 0x129e4c276)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x103e00260)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14785e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12ce52278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110e1a432)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x10e18d) (leaf 0x145e84506)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x125643274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f6774ec)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11b806)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2026a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14968b288)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5602c)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12d82a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227448821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14267d4f8)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c7250)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x15069928c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12a8a4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11f637270)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13b66f280)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x11f88e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11d80a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)) (leaf 0x1f63d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762744c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xda19426845)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13de744e6)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xff5f725e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x114e2226a)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1458da)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13c848)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x15629c51883) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x131832)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11b62f26e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x129822)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x152e9e28e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc54423406380c6105441f43e18d4607c435443df90761ffc2c143dd908e152c1edc7db0f910f1626d851c877f1aac47486a8877b1fec33486a28777211c3e788f50f950ee6396872f05090ede117822b0d461fec42343b588fa20ca1d5c6b307550ece37786eb10a50ec613f8265075f08d411b8274875b0e7c34883ab8d6e0a721d4c48110650e9e034817e874b149c46a852085830ac442182a5058221043f583a481bb036c06e829a874b18243b9874c8747199c335828487430aac3958840873f20fc346820f0d210e76187839b845a08a413a439990660a1c1cbc05f01610e56119823104e90e4e10b821d05350e4665a8cc485c70b8c58f438f85c62c721c5c2e316350e261718b18870b0b8c58b42d185a228d21bfc2d114650de61688a3086db0b44517436985a228b2169c2d3144d0d961698a2486c70b4c511436185a628821afc2d3143d0b5616a8a0a86b70b54504435985aa281a1abc2d514090d4616a8a02869f002c4fd434b8602268a1a4c30113410d0e180899e86830c044ce433f85be2602172c2e512e10cde172896e85cf0b9c4b1430785ce258216cc953060e0b644a24323860e250218dc82d0789079641581e4820b20ac08241e383c6182c420431590861fec30e8760861f09dc132430d86560cdc42184d50a490c2e25384a910a50c0e15084090ce60ffa174c0d110690b8e589800116290b8602f805a85b725e44bd82d7882620e216ac9ff055a2802169ca1b143a044627084e31076044442142d194520ae4515409588be025441e40c793d627a44de8885137d03064e980c113a9002e00589e513a6275407c800b05d60c044f280c71326268c4da800b06020b7c4f280c713ce272c4e689bd137e26c44d0830b132103e64d388831351031e4ea89d3131221d44c5400b861a031c18089a505d6265c174898705ca25dc07c82d305aa0b5c16d82d10016330c66089068017002c48a42d185a2248a16dc2e112590b5e16d893a85ab0b5c4a542d385a6256a07cc2e312d1031e18082eb05be0b9417389b91376269c4d489a3132626544c4898b130625c44b180c705b20b544a18945127e24cc07c8930818f254c4a6894f018e0c0a186c30105d60b7c4e789d1137a26fc18489b513462654185c98112f221c44bd4309937e26f44d3887d13510c1e183892f053e24c2183c2d512650c0e245883486032664157899a85d70b7c174898485bf0bac18082df05b20b544aa8957129e250c4a2893f126603dc498430185ce2592175c2e512e50ba617482e705c6259a174c2e512e90b9e4ae800312bd0b964b582a112d90b8e16982df12b10b4e16b82d312910b5e16d82d712710b6e17082db12550b8617082e3198232fc48242e38016244a170c2d112410b7e16982d9128d0b4e16b82d3126d0b5e16d82d712510b6e16d82df197e32f448142df8016244216dc2d1123d0b6616982d512690b4e16b82d3124d0b5e16b82d9197a32ec48042d98016243a16bc2d112390b56169892505aa0b5c65c8cb711f90b5e005890a85ab0b4448c42d385a60b5465d8cb911fd0b56005890c85a7246c168c82f122d002e41589088013002445b800a859f002445a800a85970024459800a858f0024458800a85770024454800a800f002444d800a800b00144318006857300144308006855f001442f80068007001442e80068003000442d8002855b000442c80028543000442b8002853f000442a8002853b20c4416884e853720bc415884c850b20b4418884a84eb20ac417884884e3209c00542619046002a12bc821001509563d2800a84a71e8c00542518e3a002a125c71b0015092638c800a848f18cc00342458c62001a11fc62f000d08563168006841f18ac003420d8c52001a100c627000d07c6312800683df188c00341ed8c42001a0f5c5fb000507562fb800283a717d400141d18be2002a0e7c4f7000d07362798006839713c400341c989de001a0dbc4ed000d06662758006832f13a4003419189ce001a0c5c4e5000d06262618002830712fc00141818892001a0bec447000d05ee222800682f311040034177887e001a0b2c43d000d058621d800682ab0fec001414f87f2000a0a0c3ed000d04fe1f58006827b0f9c003413387ca001a091c3e3000d046e1f0800682330f74003411787b6001a08ac3bf0005044e1de8002821b0eec001410b8772000a080c3b7000503fe1da800281fb0ecc00140fb8762000a07cc3af000503de1d6800281d7001c1d5800481d3001c1d4800481c3001c1d3800481bf001c1d28004819b001c1d180048197001c1d080048193000c1cf8000817f000c1ce80008173000c1cd80008143000c1cc8000813f000c1cb80008137000c1ca800080e700241c9800a80e300241c8800a80df00241c7800a80db0e2c00440658712002202ec343001101661a0800880af0a84004405583de0012029c1d3000101460e88000809f0734004404d83960022025c1c90011012608b8004808f045400240458226001201dc06d000900de02b800080630144000402f809e0002012c0490009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17de3e888468bcb1f3442345c18f92211a067c0cf1069068e0d1883c834b069441e41a1834220f2249c49310690ffe15083fe892f125c41a448d891a20d224ac4951069123e24788348b77170441e438d892220d21acc5bb10790d0e2db883c85cf00241c6407d86b201f44f989f513d627a4063834300fa27cc06389e913d627d4251883513aa27644e182e7134e02544d443439066038c4e989d913860b9c07cc9a7011226a203ec5e5068627544e980f90686274c2fb85e500fa0b9c4e289ab0682166416d8337060e16cc191893d10d224fa2fbc34313a6179441989bf138601f417340f9937a270c07c82e680fb269c03e89a88beb06ec0d344f1979a13c45e745b9907a16e446c85bc828b051441b408d8122023413a45f19066172420883b4877b18741de45ef855209d2069c0d3106916ce2d9895086870d0c4ee44398872322a2f5c439191117961a189de85b70b6c4be45998b322632012c033004a07da2ebc839081e174e41c85930ae9160e5c0821f170515e655d8597157914765e686b9179d01560fa805503ed121629a8163053a11ce002829a87bf2be40df8af6878f2b245658abb157a2abc44c8aa68783160c41d434f84c621ec1364349906602c443b80ae867f17842db432f88d216da184c79b065e210a180c1fd10ce07e2175c84505690b7e35a86b110a50b5641d842d07bd070e40e83c6837f179441e81bf038620ec2f58834833f20f40d584e082eb20f40d5819f02e705d40b98274852b0a4c14a883505a710b424642d189be147212cc2590d7220fa060c29f078102f641c857911a615d204ec4c90ae1002e2e985d705a20b4c1728a1905aa0d2419f800b05be0bac18089fb13d227f44d38309017a26a44d389eb13d225e44bd809d08e620ca05ec981132a03044d489a713d627a44c4898b017a121441a40c1934626444d089b7139603044f0433f867e26c41a780c7138d0d261a780c70692272c4f1800b13f9175e0968a428ba7291c52a435b825a2902172c35b0ba60d0c4f182e5069227322e9c9f9068627744e989d513ee27ac44389e886870b944e489c706120b9e16c89ac85cb0b6419f89b285b30d0c2e985d705ca0b9c2d982d88baf0b6c4bf45d38b32263a2d9c94d07b2253a2d6cb05000e2c1a2d4cb3f000a2d0214cc5a9106a2fec14c8bfc8b532fec3898bfc864320dc62d832118b910e621c8c870abe321221cc8410872321c1b78c84887310e442345a7994a0b3c653434b995a00246574349867e26dc1a5859905d6264a19fc3490b4e0b6c19f45a78b32264216dc979107225ec16d8063106504b651b8837147204b4422459b9662187c599417f82fe20ea2ccc98900d6262a25bc9e913d612dc258829c87cf20ec26f85dd07cd162e14e8581855e0a6a2bfc6550afd15de2bb883885ef310417b8c428aff196c14e444d822201ac2c0817e889720d42ad82ef88961134142419198820bbc62141418a4206440a0829c8afb21043a788e30ea115be345883e8adb15bc41c41918a3a0644290456b844e088414d45698066089c0fb4187830e20ea1b7c36f0abe21021aec35d108d159e41a84690bc212322b2c83702520c640a3418b831606dc28f455f8fda20e22adc8350922146c2acc49d0539155e049829304cd15563eb871f0fa111fe23f88328aa700d441b419d907a059c09b81bb033914ce03d883480ff01fc04182748a5f0afc15e82748a4f0c4418b88508a4b20fc34888e30d25146e41a849102c21232289c39303ed12d6346883e89671ab41f886a2895f12cc25a8852895b1dd43b8876f0ee60a7425684af10a514166208777188513de36086c5053912ee41e81c1023a06820cacabb032a2af225cc4b90976214a1f2c68707c913d63c0877b10a513ce26d82848873321464384390fba20fa278c6bd0d760a72277c7fb02ee1ab2223c709088d13b65378a8489a7210c26e84d289d71fec33f861b09d31ab446386a681ab035441a44e7908a0ac2272c695107d138e42282b089c3067c41e42f985f22142269c8430ffa0ee4267c76511ce1da206bc8350382035a223c5ed088d131e42288ab06090c3619a830c898731bc1638c708983205c41444bf912a067a1f8c17707e112f641e81b907f912a66208c430f0a1e1c14e443d8c3a1fec21e44a7906a071406b448b81ae20d2244c703077d034641a887301a112063e588e10fa110be13388a504c501ae035842f106911f65d28bb88577301c15d8c0888bf324422f44758b1620ea0eac8430c32075422244338866326a22fc433193111263b8876f10a5111e40a8828888b1d9c4214443892622e424a444190861d8c47d8766886b1fec21a443f88960ffa21ec3fb0d4510ee2a184c4883b200c20e42ed98820bb46214439990a0dc464344378ca222f432744358c3a1a8a219cc950596325a20bc417106910c641a83d70829107626f858287f71a041fd44198b7623842e04417891a232c2474415906a1784227848c87f30fe4419441388ae11e20aac15505090ff641e816b07d10fee33f828482f705ec0e4829c87f311e4465847687ef05f414e43f58c2e191a1f9c6ab11e61a921f8c2470539063655d818d15790fb60d0883c875b0eb441f43eb90860ee418a43e9833a20f21f3c83b0aa21ff42c143e58d0a0a12035c06b086220ea1f1c2a50556)) (q (ReplayFast.packedGroup 6 0x125c463838c8eab20d424d842309251d4e21483fe8ea320fc14e83ab081e18aa3a7c83b09be10b440183c086e31fbc1b8883e8e9b04fc09e862c8e9715c40bc85768e930c6441b4421884220ea3a3c081010a09d23a1c309060907860f181e1107d1bb637686f50891181e18483350c8d130630384c08e7b0c6401a81f48e77135c2c4415982b208820a5c309060903d641b81471112052a079c0f501e6214239cc4ff02520d0a39bc79905a11cd627e84fb05091cc609282748c1b180c30686448e5717642f384488e4b146c1c6813f0e15133e26788428e3b07dc44f81fa8e3720cc206849b07691c66265829c8e2f132c2b947158e421c8c1424713824220da210c4210b2611d446b85868dfb1c8437e470b8ee61dd414e470985560a8c15888410fb2170216bc2d710651c1604286ee8dfb181426045ef854e17ba37cc029010a047c311416f82e205bc13a46f7805a157a379c1ab036616f20adc15902b60a6a2afc1df063a07d21b8c55f06e22102377c02b026a188a375c46107fd1b96393872905091b8629f88388dbb1bcc144883e8db31bcc3788833063200d40fb46d7907a13f423883428d1b21141514389982e2fcc1c4468b97a22f82343cbad178519ce5d68bbe8c9f2e1c5ce45b796ba2dc22d4cb5d16ed0f7e1ef85a88b672b0456b45ad95822b722d3c43f1555166e54a8aaa8b332a54558436986d22a122c5ca4b14c104b60968a5a89a7292c52d438586c21a345c44361866e16b45b9433789a60cdc1b083851651134e2cd8b5e866f134c19b868b15dd134e261868715b1130e24286731585121621f864f155910fe21f85b3152d10fe1b485a7150d0da61af836914e10d7e096835f14b90b861508013072a0b82096c351025a2932013c29f0082009a110c2270cb2198c110858a887714b40af8484887320f427e85e108ca16da1c1c4fb0e460ab426d84c908750e06340840505421534214843e86cb02e404f84d2867b0e0c19e41e78702079a083c381020d0b6616c8364860f0b644ec83070b3227c21a8c2d906a2130c4ed4321864210e2266c4cd08711b5661e8c4e8d9f30fc62646cb987a3132364cc1d185d1b1e60e8c2c8d8b2fac1c546c397922f72360cbcb17b51afe5e48bda8d7b2e945dd46bb96fe2e4a35ccb7f17291a9e1bc8b6885c72b8c171469b95ca0b8a34acab915991a4e55c8ace8d232a34550400b801629f21bfc00b14f50d964ec835085b30d9416c89ae86cb26ac4e2434b993a0d2a1adcc9d194501f603e8a64864701f4531400b80fa002c53342e58646293a03ec69106b60dfc1b2807d05ca285a348c32314a51a3e1918a50869732841a54433992610ca21ccc81087117ae63e85ea8643316419044cd98ae0c821c7cc5509990e2e5fc838e85772fdc1c5429997ea0aec14c8c0085770aec606468d96de16b62cd8b5a86f32cbc1bc436d965a0db21b1cb2b06c516a659383608b370e142d685a9164a166c59a45a98b522d0a2d6cb4d169d0b8e57a82e286af2bcc1ab434195e20d021efcaed066d0e1634583850b5a2bac1ef8afa8b5b16b4584468b95aa1a1e55f86739552193e54985b39506169e536836994b20d7e0968a4886a327bc183412d8b3204b41b4835f142227b41a8412d825a28ea2ccc9d7098726ac4e042db927e0b6a1c8c93d05b50d2e1c8834b0b4e32aa1a5c34b19650e461c884c30b4e32a2261c34b19610c862618c6d0642318a261c4c318ed13362668c6b06423182266c4c318e90e3e1c7829918090e3e15d8c1087170e2c14c8c0287170aec607438987120a645ff43898576302a1bcc3790712166c59e43898b522d2a1bccb4d16ad0db61b683790b362cea1bcc5a916910db65a68b5486c70d8c1b6859b16710db62d48b4686c72d345a9436186c20d8c2cd8b3686c716a45a24361969a2d42171c2e306c20f7c58143618b5a2c421abc38f06ae0f7c58043578b5a2c3a1a0c38b06820f7c57f43418b5a2c3219bc389066e0f7c57e43378b5a2c2a191c32306f201f450a8362864704b451f4307860e0db41b0835714250c1e0968a3c85b70d042cc82db066e0c1c19185b2856f133441c42ab856e210c155872510811806632830918cd155639484c90a961312248cbf105022fba0e8c8350bb612440e8851e8983000431b86190c010cbe41e85e1065d016e150807500d2016a257c555108d12b63b78771095e12b2004c0090981111e004844687c70a8c1f1464b908e1f6439387c888f70ac4423430388de151418140d5906611ec46083a881a3034406a4419883220f22c4c589107515d62ba88388ae715cc41c45878b0e20ea2c2c585107517ce00385f28c8b000430042c7858e1eaa320c74d108118fe3b188428c6b1dac42146338eca210a165c2cb101918c600286348c5f1d8442143878ed2210a167c2cf070d02d605a883288f311e4419447788ee20ca316c47b106516f62de883c8c571a4c41f46298d1e20fa313c691107d0fbe00183ee89f30ae427c46258542016a057c0af106502c60588832816702cc41940b7816e20ca311c29f004d052e0a58836828f051c41b4143828620da0a4c149106d0c161828844898b0ab42624185830a20ea310c74f1081187e3a888408c171d4c42045ff8f96211a2fec7cf108d17ee00488288bf31f1c42345bf8b7e20f22b8c5711071) (q (ReplayFast.packedGroup 6 0x1bf21b7c36f0f620d720f2c1e103c9162e1ef858a81a720d403380d285f314f417c4887837e06ec1e0c3c1107522160dd883a91071fec2fb487d8fb6179243dc7ff0bc921de2a385c090eb211c2974307908e19a43fd830690e71fec1dd487197ce0aea436c86d10810c7e18f82ce90df026413a486d8e16132c32044c589921312434c1bf0eb11f0641c87c10ae10be620482f890cf0a4c13740958116023c13a408981120254419486589220e2a014c077023e00a2431c505108521861af836909da057452b421986320864424425b84b6147441f485f906a034c436848a86532f4c14cc32917c60a623c4c7891885096e5e6825b179d2176010801f13d627a407880e510661f4441a4225970208945c142239706088c5c0468b9702228c5c143898d160e223b4c6ff0ed1216e41a870709190dc61b8883890b3115c202853d05f102d605a88328f9b0e8c35447c191b615b23dacaaf1589161e41989bf0f9906563da883e831b06540c688508a4713543cc851f11b2148a1fbc83b0f82161c1fb441d883a20ea33cc6790cfa0a1217cc67d08560ffa015c139001a00ac17c4857805607d21e3cacb078e2a945574855834a21e41f44443888620d2257c7fb095d213e047862285f309d403f862285e30bc442842f79882310c17b82f8909b2aec2d18abc909720dc0d58146909307e444e81f68ea70ee43a94103820620da03ac07500ee09d2012c055004a0a6a418c2e7185120be206829c8eef0bcc3bb8842905b11c4237828490570c2419588430ff618d2203c4070c0a0a12319c8430c6a235431942d78b92104423c406380c60b5a414c837063220a236bc6d710791f4e2a387db0fa520a601a8144904f1f643e94825850e1cf2411c79906291b5e2ee86d690431c7c3a9c7fb0fa517362e681468207040c15b884082ab11c41f24113822607ac0aa454196da2e345ac85b688c709ec117826482db118c3a940b38a8205b441d403b816200ec0594163907a021c3b6415f94d229ac0af81630535156624d8558903f077c18981f4903b05140248146901b20d41c688c50929202e1eb838c9013211c15247f7805a049c0a247cd818e0d443e389d28df70e6c3b346c985720a72362c83f0df618a2347c83d08ba206c2dc4601889e16ea248c4910d890e263e6849107110a66248829887bf180434743378efe0f7a16dc6010efe0b6c19b8b7686c71dfc1b144c38c020b6c2618adc86db1dfc1b646a78efe1a9a172c60105c901f6300807c86c318043bf82db06c1169e30082db0b4d121630082db09090e1616d86010efe0e145ce412d85b61804096469185b618042618ad686d3180416d836886bf180416d835e86a3180416d8350818f180416d80c6887f180416d843f15611336005869087230e44266432187220c821c7c391071d1b1e3e686c887171f3436342bb89220aea1bdc49117da0e2a194c7cd18310b9e3e68c1a852f115422c8284838f0dec1948297038e0b9a19fc33f10791fc641e884509c2025c04c85ee826f04dc09c82748fdf151c41e853f107606e40d247ed878e2a3c54c47e5906a037c1e5855a8b4716942d1829c8cef210c14e870b0c26111205bc837035604a40a240b5816e219405a46758cea19dc14243078fae0c1a3efcb8104422e0a3dac6f10f691f761eb87990c8d018e03188388fab211c2a887ff0bf11f464f584a313d103e64d389a901f2114c41947cf907a04c40dc81a48f930c640948585915e0c1210cc219043621421e0c58511b60f022a0c54110710dfe3bb82f510850c8e38786ff085d002e300837f0646295c3e787c900150c8e191800a8f9f057452247cd908a0aac60a4601941a18045068a0f020620da300c841056e283a1c8c60110890b6e41b839100720b6a3e5c28910651f26172807c823b20f403c81c102391e3e3c7878d05391f1e4f580e313d11de63bc83868f8b09ec137446788c6119c142475f8ebe20ea3e1c041005300a431147c18926046424647bf9066127409e847e8f7322fc31647b7893e128442941e3907e078c3dac41109691bee46084e48aef15dc45f86fa8e2f20d414e83cd0ab51bee41c85910e2d15de41c8591099615da0e4c571039215d2144c2890df620fa3d9c02d0c451eb609f813d08ed1eae41a842d082d1ea60cb851e8ef30804317476d907a06ac09483ec860f1c7c2ff42d9907a06e43bc42278d461db43568177053907ce11381f2818f0b6406383068f4f2d845ba47a598821e3c621415d94d2057453547a3984a30da3d0ca690a6a29aa27bca91153105960b2829c83032f3427b8bce82f306040bc86268b0f161c0cb83c08f3f059c0b48274823b20f40d5811d07d91e76534852d14d51e6e35681770d45165655d85a31579037606e80b285ab1ffc21682d5032e161a2c7c58f0b291e561eb88348e7720ec2c8873a81e327ac4f480ef01e20a6a3c3c4c50509072e0e585768b2b16544294785978a2f5a3c1c29310691dfe59081e116451df641e81c10ef304c41f4404380861be23b6c6110d5a08fc328476b83760ff23b4c6110ca11d9e13d826484b3096414d47658b260a723b1c1bb10691d8654c8aae8d5310241ff43f7906a10b435483e107ee124a207c40f0d2d1d7e2c984250b0d1d7641a870d106a10b41eb848c8eb710141ff4759907a0fa444681a28eaf) (ReplayFast.packedGroup 6 0x246e48d81fc927310442e48939024611e249cc5c90be224e406a47ad8f5a19224a1c7ad07560a74106862a9283187431a493f900a1a8a49ec8350526098a068c20901a105ee1cf817a91030994440826c92370a2448d41cf908613540e788e29277210c26a877511c51d962c88764804f00b40134939807224de14481f4926b00b40488026926300b42aa478f811a098a38bc835089e1c343aa8716832f065c0e78444870b09fc39e43618fda165c04483610c9e23dc1c247778eee0abc3c745ad8b5a0d02493c8350e0e202a486c4271251241e423867110f923de3458b6c8f071e0c4218c8d100a323a3c1cc8d06fa323a2cbcb970b2e2e5c3368b988b2f20fc1178b98878f2ad41e3457588d6113c3c1842e8397073c0e545718b2e064c41d417b8ae205ec2ba48e9907e199437886268fdb29fc0598a808f5720ec5538ab30fd91de6043827f04c9152641f834f04da20cc14088f689cb03a442180df0c2a18cc385884109ca211c47444e5924e20fc33487790a92244449384e50d8a20cc141883f108603a406f80eb121a1eac41a870f120d249e42288430c2a18cc4988927108d24c649888430c2a03a406f86330e1624d42a38838926b20f404c8841012e17ba499c20303f924c63bc88430c2a244449886830d5a1c3c21749318ef20c3a497c033043a2122496c0330a2524ae4188c38925318dc31c82848ef321143bc88471086249c30a8632924f03a406f870b10820a92492c03903e90ece1d984e490af0a1c42b47798ef220e2491c8410ee6182a398c12b0e6124762db85b38b660cda01cc039106d1de62a3867b0ef202cc48e492181fa11e248fc83d037602543ac491d908a210c41e80e901be243430a88350c6606ec3858841054e0aa404a8759106d246e01c84789233077c0fe41ef83de091431949179576063c55e47b583262a3c55e8a990f69245641e81bb01261d62489c1bb025206ac03c81a6922307c41238632921f02cc47087ce921b210c30a8633048e13a2485c70b10812426149890780f6099a135c29300f609aa482c8450549240e14286790c89161e11c826286a3022441a89d30fa20d7a07cc08906a2161a044c9a7135203e4044883492032a6c55788b28a9307b410a8632816702cc2a4883c91ff0f5c386865291fb201c5bc48f7882215ba47acad30b622b42478c5430a8a0a12477c8e710890d461a880c70fa227523bcc8431076137c3cc877891db211415248e9908a0a92473c12911cb0c641824407907e1b14203852491c71114474838691b704ac09283ae8e9f20ec2f4874e91ab11fc1da803903660512466c83d0b9216e2465c83d0a8e16e22b5cb810ad62e0a462c341158a2b6a178cb8105e22e0a2fbc5f70bf1230e10581f88ba71bc446141c98ba60722020c3d900821932461c4110d2d230641f841111810d063638340866f1b1c19b43578d8e0d5a34dc6c70d350b8e36382e286c31b1c1b043858d8e0e1206ec833103a0372460c83f0fb612d22fbc8df0bed22fe41e81b907d11556048803f0c450dae04380931066114c3ae42cf86d60b3a26cc4d90aa90cbe41e84fb065d22f642282a29173211c3ed86690bfd0f6e423867107b522de423881b0cf617e205bc837006a02da27bcac9078e15e427b47778eee0dfc14d4879855621122d1c5a310711f3e41e87cf10f20b622cac595107122d65c08663170522ce5638a8f0b351d763ae85e9106922c631c83d50c8d18fe421862f11ee18fa456c3cf0cc61922454c7d71041229e42282b0905f20bc41f4047907606ec0c2804702fd22962088476891b10a424648a3836606fc0d2482f905e0eb2437c83f0d6621ba450c54b0a9a0a123b1c7630eb1227e42386830bf11b1e57481b315cd01f6363807d1126297a03ec07d14ed224e5348a6b1126295a255c22b0ecd129625284ab05390626043842e829f053c0c48284913b20f42ee84ff06850e5e41982750e8e0e5a44dc547108e0ac232fc7930cbe19223e1c12b0f851a964198287006a0d222a4c54910711186230846505091a8e35188ed0d49226638786ff04d9225e387870d04c6024c41a48958262069a0aeca470b1620dc5398a7502ba295c2694891907a021c0d584be911f06fc0dd87950a4112fe41e84bf07d9223614086268ed71dac41e45d78bae07260e4829c91171a0c187487f80720302437c6090d891eae1d5829d0c2a1ab23bfc27704d91cae15982b50ba91a5641a870d0f551a4e41e84e110fe0692165c7e105950ade34a869315762af45598aa711322a920acc13f023612520a4c837056e132c0ac8148892320d439587248717210422488530fc21902173c49105cd0dee1bd82e686c70dec1c5434186820d8a363c07d14f10b9e17386c686f30b9c615436d86da1dfc1bc8b6a90db0db45b3480786da2d9215dcbe90575175604b886e88a70224229883486fb201c1be883a88db02242368834836720dc41c85d5036620ca235c08908d620d23e6c0cd10d902e605c87cc82db1994204816c91130c6441b4601907a178430047e5819a1f923e1c0770f851f263e4884490ab06ac41b45778aee20e216ac2d51075130639084c08dd7151420486ea85c300341704029807e00a2364c67d02d90bc632c856b0cc61b220c8cc411886064417847b190aa20f220dc5450836100c37546fd8cde)))) (q (q (ReplayFast.packedGroup 6 0x6ac03f80b702ea212c02c8083103a04142a7814d00d904264228309115e26da036c06d02120cf419c49b7908620ec26f88b28d1f20f42a385c90d1d26d641e85390bba16ea17cc63705f224a2486c02d0a5d225e41a890d10b514ae41a884312761c0c3b980df0eaa1c2a239c473112d12964f584a513d114a6294852b10a5257e41c85430b92257a4d9c5c90c0126c606384d2935f2e3c4a349ad8456266613b8880931f01a43124245848a2ec24c4c7eb105d17a641a83d70bd21a52068c20301a11366237882d0e6a1362459c8431006187431f46ab978e2f5a17cc82d05f1160635b86aa88e72a9c41d84730b0222ca4c3c98714d125161d782628d37132c27c402b8022003c015436d8d360db2171c2e306d91a9e34d86a688670b8c353435b88660d6a35ec9450d7925264a28bb6928f25145da407d80fa25221abcae106ad250e53a894683930724419493d928620fa3d8c7b1106524c6235893c9227263c41e433f867e20f2442c5471109191639086448baf11b42eb457588ba15d2473c16b1225238e15288468f9b239c42240b981c21f3204dc09b0171223e0dc888e8fdf02cc3f744c58e4613123b9c8e3108504160818104829f04340a74127824e2622013c127004d153e0938590866f266419b442b87aa0b4220ec83b0a9e10ac2ee841c869f0f2c1c642e984060d3a078c9eb13d21dcc07840e7845609ec132403d807a039c17444d190861dd426888e2813b027441c41f3806607ca480c84311c618d4402844c8d2303dc32345cf8d220cda08fc11f1261171e48088328893173c2e384489237087c0fd45e39002178a26bc28104ee135a354c41f0d5117ae2f589529203246c0fc48c39066082c48d88c28f6b1ed448049ab850207d401683af12b526a614c8bd3134f2ef45e044d790660b5c2f8812309ad254e1d5870b12a60a7226bc7eb129d037e41a80df09ad130e115830e8683130c1a042d785ae20ca4d2c0b30bfd268e38586348fdb08ac13b87ec934304041424497906a156424b855a8c571adc31544ed89da16624cfc59b10d613b24cec6ff116125d6070897493371fac2e94999951e1a42244c8350e06122422186b30ab11dfe115877e932f265c41e449f893e156425084d509ea238a4cbc16b1229254e30a86090c610f0641d8803085a17a426f83c082bb05744a3494b971a252a122cb6104891ed617e8ac48f631564177847e8b0313b400287b502bd009e047802685fb15e455342fb9882310c25482fd05f616023b9c0050949020e41e87b10342020c0b942019086184c10086348d8f184c363823f041a1a5a0c7cabb157a063c4a9471990861dcc30986348afb1c642be480d81d6037c074867688e72a9c56288b3101a21320c9cabb157a21340c9818f08e5265655d8abd0326063c1c9499386f230e20d4c1a9034d131629d84c492c31e743ef48b597022e0c45a85ea901b1e84276477b879a203229ec77b0f6d072641c853d08ae0724345c96108f115064a5868b0a81067e41e8087033d09165ba898484030914100499195be0d5a4c7c5390b9216f24c6c6090d2d262e5398946931302642c84987887629aa4c2cb8b1295260e01a884a86170c2c385498189da2a6a48ec4ed0b35165e48e859685e316dc178859692ff2d8c5ba497d9716252c5d8497b8e161112435ca6914d6057c15789328fef1fdc41b47e995b60d023bbc4ed15362aba12fc25f03e907ee0fe886b03f51bbe62087771885131626e84c480ef00fc03b86ee8fc71fa43f1885292f30a14375c4290dd50cfe2f0833f11ba0d624bbc5b70b2d25d606583ab084612224b9c27f03e921de42387db10ed25c6133842f111917ee42382a48ae32aec2b88abc8bc7178c2fd4885907a02cc29f888507d125be0dd809307d125b6387895692d7184c32c864892d318542744967841a15ba4b2c83d11e223324b1c7f510a5235e144870f0e1a22644ab883501220eba2ebc45d08a21dac41a44cf91ae133a06ac8390822035423c81230bad258609183b485230a44139826692bf104404ec7eb0139257620887eb070612d4302829692b70a24378826492b31bc423c493d889e117449e495785121bc4133495590ca1b2a4a9c571053522a633488a892a3291c04447118e2217ea267c0df01d2133a491c8410c12248a322c6050c3219124a7c93b105f21bc417494d8c0a12d249bc3cb0539080610086c6926714b429a829c918f20d42f087168fcb20d4437893b105e135e2ac87e50796125e4638496899f210c3858635099e184c26b829c912f2aec56247a98ab20ed20c5c18b0ada07343d440d581aa00e4430c93707691fb6499826c8f0720f40d481b5034911de08c84768d8f193445d86508d471bfc44b46578a6a051a327c605032917ae32c829c8b2718742f54591805a188c10481f88b1f164c2c8858f0cae0a722f5c70d085a200c35140a381461cf222fc5eb08bd02263f6808910c1165e2cb864e85b71fb404486c705b5130e04487ed09851af62cb86bc88fb165c23e45a781121fb42d3448581121fb4242412d811204b2348c0890fda1a421b4c0890fda0da21afc08906bd031e04480c689db1fb4276443f8fda022421f44cd8fda1332005c7ed00162a3455144338f0610ca22fc78308bd252e2cb8ba092931fb454549478fda2a224a2c5971745) (ReplayFast.packedGroup 6 0x23e43ea456d8a8e0d163ec85fe830b20e41b883450ada16940c247ed908a0a9202dc05f00b50bf642387fd05f908fe189891883e307c411f86488fcb04a427f883c8fbb02cc0b583ba8f97211c29f87fd07751f0642187990c7d1ed637f843487eb1bfc1fa479597aa0a623c7c547104d1e2605c829c8b8f0c042e3401b8632006400d892c8f0f017c05a477d8fb21df2084c547050a1b9426481088efb19ec410477b915a0eaa1d9c2df07651dc63a581cb05391db60d985c90d4a20da27bca990f562ad427b471b8222137c0bf40ab90861e6405546e19066104437883b4887f03e41ef8a5f13162a6c21f87b510711b1e15a82b30e8d1abe13d817887ff15141ff42d59076177c16a46a9906a1c2c18583cd07190c461888304839312140e44697954e173a32bc70d08461aba2aac879054a17fa13ac55504e9195620f83fe85070a0c3e5415f82be20da322c277103d18f642387fb116d18ee05988bf0dc220ea315c61d127d175e41e81bb0f3e1d622c8c637105915de42387d70aed163e09883048aef1b942e04573851222022a8c3af08c1153e23e86be82b709fc1d7817882af04840ad81568a771d1c132451f875625a414e43db908e151c40d83da89af1f6c215448f892a233c24744cf908e154443d43a7838a0e9a262c8470a8e21f2257c8470cd212ba25ec74704fe09ba25dc547115112e61d18978826b14e42ef85ba825f04d4097448d98a20e3a244c7891881078e3f581e2890f014c22bc2bf08ad0c2e3b78771061511d609088e485a7177c169446185261e3a097c12f04e9115e3a383b081072a3c54c8083107110ae2f288fb0b81103e562835680ff0334265807e881b1c2c32043fd857a0afc3a343f9908e206c4834309861221121f6cb8f0d790f2e2d9857910710e4e4c1883686b701e43b6434b8caa163a18dc27f11010606065818085ff0e6c4cc42fd8aa217fa17cc8470a7e22e2177c29711990b463ca885a808301044208904813b027438542bb8c3a1c343ee41c98b5a0bf41a041c38bc213ec39a84610919037e06680de832f2f4c15d417980f6219a0bac83d025222420a7c86d16f1016e0b8805a826706c416741278d6e103a091c3830509042e2ee84fd07a20b42084c7350f0d03ee464847481ab023443340b7881a18aa056c9eb097227a204ec40d0d6e1a5a020c845106e0e1402040838b321ed2036c81d0535010641b8845008201b441c88af057e0af443c8319061202b203fc5390eca15ea036c8330082211441b8319061211743788879115e20e416b803903ea20cc22e84d68083211403688390fd620dc422883d025201fc18c8309106610440418839106610443f58837108a20f4094807f06320c243788879057a22bc15f88430c8a042c04e80b302d605cc41d802d02ea15dc0fc80d503661fdc40e8103044215cc3b280b7109e187402040b7906a1c1c2ac877a813b210c32288330de210443f5883d02520c6418480fb106a1c1c07e810909c21b1c0d983b50b8e1c6c2ac82b90996065c2b6408381fa1f24261884310f20af415f864513560e7c2928083107a05ac05b408389c2020c093883710660c6415f89ab057a10443f5883d02520c2427087590366020c41a82ef07f2132404e87c10ada053c41d888f0266048a093c1b3106a04241da85c70e1a1c6c2ac82b90996065c2b6406d906e20f409482bd115e0afc152806c824707341d54083923e020a07dc843107a04a404a891f0d261df43ac883b036606fc0ba84790f820724264828501f610aa085c843106e20f4094831908da114422d85d708ae20d441d828502ea132429d84dd0f8215cc0d9876509c20fb425d83cf02e606fc28f802d0cad042641e82bf057a21e4195883302520c64184812701fa0ebc0b984e103660ed42e384790406048c1378277129d03f604b80990a5d034642187fb1281028e1ad834a80ff211441b80a3070a20e403f88af057e0af443c8319061202b6421861d106624ec05688330b9210443f688c3042211ac4ab895c815b02b414489ab11ae07ec04688ad0bd603a446340ad9066210c056846b09862572056c4d7124a0b5a055c84309be22ca051c845106e028c1c288328147042403f8845115e0bfc43c88390fd620dc18c83090822172422e86f101fa00d439e88250602028c05580ad032a0e7c4148147103a18140818179115e210c17f831906120cd42c880d1072614bc2f082af07060a8449982850e6a042a0bcc63911d623c42bd8179032d03f6378807f08ba20e42e48411108a22bc43c883706320c2416b89390b8e03f431b88f108ba070a0cbc8430c3a065c2f582210c92046408b84828217042c29041c390860e0c49d89290d5217aa084c07f108a22bc41c8309021220ea0bac843099e2032084c84305f222cc0c184c480ff2114457884305fe0afc15e887910721fac41b8319061220f40ba883d108a22bc17f82a5057e0af443c88390fd620dc184806d10661044084816b123e175c03f4175870a175441984c3082226ac25a8605016e05ac48f84bd097e0ff441a81b3037e0fe401c80fd0c7618f40e1831b0fca0f2c09982ef09b6147a05bc8af0612020e41d884309be22ca03fc83510661bc4421893b0e0601fc0df81a503660ed4243848880ff1d5406f83ab131a0a72036c83d106e0c6418480350602)) (q (ReplayFast.packedGroup 6 0xc64145814d028d015601a831904fe0152405c129097d1f1e39883048f6b13dc4c842cd9066117431042c985920b344b946578d6e195a3bac8670b35096643d82588eaf18743cc88b08d7709ec29d46b98d721aec47b8b788e9f202c41a470787ae1e6427d87350dcb1c1c30c89290c8d134e07c84d289331c3424c407f8b9210443f5807e8db3047c4a246c988ba244a354c45d119911ce23987e88af715ec42042c39882141416188408d3f211c115835c8ca321e415886328c7b0a74331823e8c5b04a40498885107118864ac8832836b06d40de88508c1f0c243e6460b8c1e180c481453795662b22298ca6914d614c429b885289071bc420884828baf211419a828a85bb21e418482dd0c690d3e3ba84d508810c2e41a870b06160d3a2d6c8350bbe225a0e1c8350e06178415d82d107ae18e431b842903860f14142411b823619422c6c8430e3e1c62212c29d0eca10942c6405380a620e22d5c7b70abd169634f863280a7014c422457b8c16234c310405380a6151c42382bf057a1752029c053010e20ca21fc879108e18f440d867b0bad0ab62f080de83372a3c0e4405390f20d04420819b08d6026404b8093106a2114395852f1086211c3ec87fb0b1217fc2d58811102e014c24d8749060a0c2421f4053812e026429788470cfe0d04049883507021cac043819b08d60ab442085c910f2014c3a4830503f20c24205843e855b1754156828507a6157e3ab8834887f210c41a870d0d5203421a0c097013217bc4224301922e03c2077c0ef00c202ba144c287006a157a0afc1fd0512057a0fcc805087d057e0fc8039060218b2052c3b90149020e20286c8800b0224547859b01f2057404188390b5a0d042b8884d000a057a0e6c9290dfe191a0dbc1b7039a15ea21dca6b14d22aec55e85710b4a10ea34ac319125d0e3628d838d027e0a722a9c1e103be2104385871f0c8102c641981b30aa602c230bc0030b6517f631e88428baf1c2442140038ae2000a284c837005a1f1c012814687eb18dc1fa4493906a1c34169446782561eca22dc8450549000e2bc884d1076000c48b829a86b702cc0b5874e866720d421687030bbe11a424943278cf602920d1c2850c2e240a0cfc845057d04ee278800304b1040642386e50fb21622060c3270666214205bc2bf075d027e42386710aed0276422809d063220da04ec0b710820f5431c86ff0c3a1e643298647043e027c33d81010dd2206c41e87fb013a02dc420871f07aa18e437f861d0f32194c323809f0cf60404374881b107a21143fd813b060a20dc195882b0c7e02ac284883b0e4a207c48a409d8182043401c813d04ee09fc0fc883f106607843eb809d0f9220da04ec66910861c7c04e8632816f0f5431c86ff0c3a1e64329809f0cf60404374881b107a21143fd829f06261a3443c80d1062a07bc0cc84df107602dc284887d106e0aa42ea85d702ea156c41940b78ca6191c10f80c1021a00e409e827704fe07e414e883303c202da080c6d30f32027c31c8101108a1b7430e86ff07aa043418c88368203211427e883d0276027c37f861d0202068c42088790ff619ec41b87c9063203fc0a5819f01a20c5438c88330eea1424055855b122a20ea053c3e9117e029a0d1c1010dba18e4422813b0626052c3238653043e08fc41f86d9106d043632386530182087c41040ff81662232053c1bf0d2a20ea052c7fb003a237c2fc409f813e17f441b409f8dfe187433d8845014a1ed404f40a5821a20ea04fc09f0142119c41a8471107a06ec22d883301fe11b431c829f0f3222c4329821f10be20f418080530f3e068c05380a503ed033e10980ce821b027c0508467106a11c441e845b1066043407f86390c3a1bfc4488737037e0d6c41b489188e220f407f81310c0e222418240cf8422033a40fc81f1071223e41e879f0f9d22361aa85f891070a2c41b46af84561aba0bdc83f1066117437885c9082205ec2f843c587ae1e641e2480580720ea2044c089106d0df61be8805108507d644681e103e91f1e41b802d1039129607480e10f8e129441a4861906a1144381844282ef05f40bb848e8f6b01ac3da481f8fb21c7c3ee44e183661724270434780fa291c172423b907e19b411d4185868e06121d9c3b3107d07260e48838868309d41a0443f90c220ca1b4c81f107909d61b4843e825f04bc13a407f81d601fa0e1c1c310690bbe177883c84d31bfc134458f8b1e2112169c2d3106911d64d9883c851711d44224133851604ca05bc0b7107d21f615388448bc71e5c2f145fd8632211219cc3090671162642385fd11e617021a1c34310791206240884680b708cc02d40fb907603ec2c4448f891e20d2375c66b0dd5096612c8bcc8cab20f40b58782803b220c4234019803a00640af401f8046007c0af421d8e160a7430a8632806700cc10e4401880219520bdc68b02f51c7638f8882843b087438e487b857213c2433c951106d10ae2158846909f1fec356484b906e0c6401a82870a26207441281d70e6114ce07484948307060c4d042698e1e1c34299826884b32f3c12d82588cb31844324865903f9125641a8559053a108c24a48278a8e1f642fe4821807207da40fc1bb0f3e0fa2406c31910910d0e1ac88dd06851fde13d826a899f133c4234393906e0c641c947d5908e206c33d84cf899e) (q (ReplayFast.packedGroup 6 0x199c30286c50172045c1d5427184e2258a00bc01705fd220e4c287d28ae70c6c2b940038fbe000a30ccaa7155e18641ab40d584ee035238ccb610e3115ce2b9847888930f4c25c43b190820a9208cc9810891045e15f82bd0232045c1e68835023e26b404680b7076220fc4ad88a490fb262441f486790861e6c4d140c181820dcc1b3835c8fd30f3441a80770b2f04642cb47b5866a220a390c03510091c663e587e88c332a3c48e45fd908a0ac22fac8450549038e378845d0b92038c16b42cd806a00e416645a990821bdc2f74597822e0ea2245c8470e3e17d206dcad300a62b42023c16b008d019e41a806701b6122a2b8c80710f9156e15282b112f6210225ac977122e15c42b540038006165a241c867107904ee09d8c2481c7038c2414449955e15e20ffc1df03fd10f643c82a30bf910ae41e8469067d0e9e1d3883a801f004c00786e4880f055421543bd96c21ed21aac8410e4219021a7c8db0b090d362358264863f20f42a3847483a70a0c13b84b481932d8c2d4400980120ac2050c27f0a75002605f8799001220d41eb85ad0c320a94420834f057e1cb4000867f0ff60aec386871903a603242ea8747107a028441940c986a6130c132828104fe20cc4608838814317842ad40098c320a94420831f10760afc1a683550e5a00042d1889710f2211415887990142168c0688353069a0d5415f82a5108213543cc861b0002002433f87fb0c6e1bfc1134009811a19fc26f883b0ff61e6430d80c902aa130c18d826504c610f441f883305021c3c38587d7077a101c1e7844d0d6219240df874d0012112244bc83d012a06ec3b5871b00d204da18fc8430ffa0c7a021c043106d224e2cd891d10ba261a3f2c7e5106d156e41a844f0ab51e2e620878b1885224604086fa911b291c07c480794ae201a3f4c9af0fd223dc5ba487d948e162a0eec1dd03f503e607c898b1286224c269487b8e1e099a2bcca8f107223143bc8579154e24721b8c3710fb20d72436c6ff044d0dde1be83770c69219e0aa88ca85331a0c00e413b853204ec5e94861906a274c3e8812c80930e4c02488288b03108c2c0485f907e1fac31448278c161eaa411c1b30b71202e41e84fd067d0d2e1a5876482af0cb40ab40c7818e262c4a188931361201e4308a5f1286291c4d844cd948e162a0a3c4cd028d03fe5ac80fe829b166430582b70f5605323f4cb91128d1f4e5c889488d7b2e4435e46b990da1ae23e5c86d16f51f1e40386b88f6b201c5bd4357958e0d5a3bccac70fd10d1e1a38a9e80170d1c005407d80fa2a72305c07d153d166603e800a811302242cc459b8112166a2c5c089153503e607c858a87bf03e41ef40c7818e162a13ac60b0509066e13a819a8e6f21e43e9472f8f8e211238ec929135914d600a85348e23003438840a5814a211a372c5ef108916b606486e48b2316442d6417b82f620e20d1c9290345072613a81c88d2f1cbc34b431186222112350c16b0d410c7e18f88428d930a9442246758e3a211a2fbc6c9107902c62e480b08beb209c423434f869e210a2d1c82310850c9e19388468adb15b442340fd81fa21122b2c5f7108d11fe23f88328a6f03342d142e58e3e1f2a171c67505f9051e15b814682bb06ac405414d93220b8a0a3c7b505c503fe41b8a4705ca01f40a3883910ce10cc5688ad30d4e291c172807d151e2a7427b853702ba211406389d513a614e441b81ab006a03fc2b24147954e217c21986a715a220e40a38a4705ca01f45478a9c828f1eac5598ac90876262c52f8a57108a20dc0d5814681ff239c423812900f20f5c2ee81ab0bea21e43e687c9061205344218737078a042c3fe85b501fe227c1f2877890cf291c172807d00160adc5478a9c90c3031c1ef453790762a942bc853690bf002c15b8a8f1539121603584a310c10f1627d85e107890f2e24283ca87d70c2419683ea8fa70a8c3e983e28f1f22ac3c785ee8f8f0c643e3415582aa20cc22a84590772211442f82b10d2d217e1a981551066115422c885f107e19a414288670c0a11ac4ad88c11071219e42088450549217e0aa883308ba11ac115830e8fa70664068469789b6208a23bc11708ed11be13f8266844f046c113415582aa2114152415582aa206c235827f08dd0556420871f0ff6055433487d31071055641f884108d6055441a8469095505563fd89ad02aa20e21e5c3cb0d2d1e3e0ef885688df0d4c132415588de11c41dc881b070605543c74787908a0a920b6c8a102d91bbe41e873508e9173e0f083848b7f2114196828a8683211c33487ff0901076e1a0846b083101b641b81db063201b22cac2b1108d15062df88d10b750c062d985cf0b2a0c0229ac8330e8e1e1a277c83507a217842af411b8236191a210c83b0a72177c210443d8e1e10f430e83fb09dd00665348a6b003214d4377446d8a8226121f4c46d08ba0fa22dbc013001a0e6c187431f89be1f02146c985129623dc2db417984fe05e20d8c28d03620c7a426c843114d20864238681099d1ee63fd856c85af20cc22e82d687f3211c1ed88fb07f111fe3dc847e8d4302cc23a88388b4b1a842d2479780b614ba2d1c0eb0b451c463cf898e898b211c33484c4864b178440c88010e210c4619283108e231e5c388481f907e207c020449987ae126240fc1e10969051e41b8121006a) (ReplayFast.packedGroup 6 0x6e41e9846509250b5641f827b025e20ec03d82d5110212ac11784ce85ab20ec42187d5056104be41d82d505d60cb441d82d505d620d4216812f0c3a1c341db834310760bac41a842d05aa187438683b7025e1d9c363434380ce124c235830e865b0bf441f431780860af422b42fd8b2620d214ac27b045612ac136846b05290bae41d82eb015501de29c830700ee0c6c05b42eb85aa0bac41d8539060e138a175c12f107e01ec16a82eb108e0754341876685d704bc4d6883e85af14e415888470ffe1f64363887908c617fa16ac843065a0a2c41b412f8dc620ec36d812f0faa187441b82b10516019c303412f90761f542fe884280af04bc02b42d38e0609c20f8c83508d20c6401a81210c3a1bfc31c892903e22094144880d0e8621e433c841b08521f9c0f0896b0c9205643c441f1906a11a418c81210c3a1bfc494880d0e8621e4214864910b6198432e81f085831c8c41b8319006a048430e8825051220343a181e112d6192432086630ee1080639183190c3a20343a1896b09a21924100866103e20e32138c83508d20b4a07bc59112520a8407b4201906a09442bf8423091d07c641a85d9092209c431a41eb90661bc416b41db8c9207c44b341d98c9223ac326403f807e119a033c09100cd04ce18b8132838b21043f589230e1615f20cfc6090add055e244878b10a5043e01a831d03b225ca060caaf0b1603044c0410996c62dd42364023957a14dc55d4021804600842b540cd8196033445a40eb81d203ac45a406780ae211c033867f0d020422033c83707ae015c0ea8833106a01ec1ec819f038a019c4228843021e01540ab41d5908e1c7c3dc4101908e1a0408041af96b21c620cfc83b033e177c02b88470fb2151c1e683d3117606bc16a87ff085a1d7c14e861107c20fcc3dd83fb041e091c2648365030a19020d7c19f07a620ec02b81b88213145c1ea8108833f20cc41a883b00ae211c3ec87d503aa20ec3ea807b033e21141ec81ae83ab210c38f82fd0d060c6a0dcc8470a8e208408041af8e0a0bac1ce419f908e1f6441f88790681061642282a281e3211c3fe848a80af0f5c02b80f1106605c441a80f7908a01dc29740f1907617f405540ef883e100c1ff40c381de20ca02bc83307b2015c4228705106e2114243838480af0f3c02b884501861bf4078887905621994224897509920b0414e84d106120a2c41b40f18186015c4198835108a01dc37e852f054203da061c8430bf9015e41b8057107e0f3406188348183007c0784057906e20fc419884500ae08ac0c24057907e20cc0dc8845033e18640908319006a0f64182880d057a0afc4198319026600d4143822b0df20e5c25e81af00ae03020dcc83f03aa21140908319033e108438581b883ab20d4061c833108a01dc15e82bf0e8e0e5406187c4837320ec30e88030305067e42185fc830b0af415f86ba818720cc03d827b057e14bc29a80c305c104be04885fc8247211c3fd88b881eb00e407a411989da15e208bc28d176102a641d88030e7502464218091107e02a442387db0cd21fec240887881532114048883f01520a843758835106e047c29740a9908a024441f8905108202a442185c9106e045c07b4111954e0462048c5c9022211544228713080a0a8442180910222115428c854501521724115830f00a6143c2dd4091908e0e0434088350c3a211c3fd8845074215b44208313098e17bc3a182dd01221fa439b83230965044642180a90246211c4228277022211ac22c830f0b6e0ee411787fb0ada16a441b41118246211c42288430a321c4c054812f0b9218743fd8111108e1fec42283a104ee2204117856d1082131c184851707c5044641a870d079a1d5408888410e161d240c1c2dd0609044641a83d3079a1c3442187fb0c3a21141d084c706120b741f58737022212cc0f586830306076c187412f8bae20da091c0a9135a0f5c41a4111906a080438b40f787aa048a071c053098502a60548797108e241405588408153143c41d8797108e117428c85c907b202a414f80f707a60f2441a80e3106a172422e88471076210c1158845120a2224420819f10f20af4297816f011a016c034861d094e1894031847907521b4c25883430e16163c184811081c720fc20880e30c4201ec2538069108a14ba088c55b06ee044206bc7b5108902a63cb88470a0e241442088450db6204c40c883b08ba210c28c85c90c3a02a42dd80b30a86151447887150346000437e883f0456145c3cc83cf127607542958677095a1cfc15f8185081620dc390812e8153210c3cb88470a0e2414420845d0dbe1b4c41d85c90b62014c28b8799079e0e0c06b884702d621140dc8895108618744828841045621e41b880a90c7d035e43e893b10f102a6422813102d606e4421861d07b210143ad8083080201ac06b80a90b2e1c2c3a589008a0f172428c845d0b86150c2a2892911e21e5c42388430dfe19e437486f5108a0ec438a82750346145c2838799079e24ec2f181d50b3e0a723cbc84310361e5c19383a110891e5e4218619120a21023a5c8890e851bb603b87968c7f068c39f87728b3f12b42cf86ec8c33151c40d877c822304441d3418590f2210c31f855b06fa102c3aa835d038a01a40c24371908618fc1be837110f21d2c2ad45f3930218622cfc59f0be5045e42088790fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc04788368923211c33f87270901123e3de854d0a96228430281a286c30d8441b41a1977a06821cec83d0126067409c839c86c320f43e4884284e72db419b84b506c1039613980e48917025c2db4345908e14fc1a241f583ea18a20e5c8470ffe14fc0e541578d0619ec18740039882310c3d28002800f001c0ab408f8632052a01fc08f007d0f361e68336803f007c4b044878e861cda080c84705461c24080884088f3245c4624441908e1c7c4394373937a20cc41a89d30fa2166a0e5c84706e617e20cdc61d0f3213542d184410f5e072a002c0050f42066a236c8470ff61c7c3eb866909010dce47c85e4823326f408c883286a326bc38c802101d621ac088411986960dcc08c42cf954e26f407c883313a60d4407b82ce88cb03dc55743bb89ca0eea224c83d08a611443b142e5908e1f6417242df907e0b7c224420f887616ca0f6c20f03da13a2231c5b308760cda1a5c1190876291c1a540cd819a13c222fc0cb01d20ec222bc799127621e2224c7e30c4d10f64de888d106615c44c0837393d627a442e84b1130d0b3e557847284f321442938278836b0d9c1b9835c835306d40d4885084f309e40d682ce8847114c22782d8884320f42ee85f6882720cc2028412883700e423f42f185e2307a20bc9a705ad103641a87030ea9100e184893a88030df432843fb907a02543b543f38ab21e0429e855887370e6c13b826e803b19a400e429b80fa0ada069c093052610ba01ec0d3007a0a6a1f5c42308850f86149808d085d0396147826681a720d407280d2879326f41e4883287ab26f4430883287a700844cf4317948e0c5a1a7c319069d0f3601080eb10d50f2641a89d30fa21dd217fc4d504d1008e5b6899111fa06bc4d788c500461f7a0d0cbdf05fe0c845d481a0821304245d843b1906a0a7424a842308a621a420b4397889e17841cb4317937a20cc18b891c872f108c24d8498862f1e742cd889301d212da09dcbb10d561a1c438832902750bce61382f282773094179838f02760c5a1c8c13f075104ee624850502750d865ac8360871f0bac36a850518650bc6176886284b70ca43ca825b05e219ca1c6c8430c3a1fec43c873701a20c8c2594379908e1a143254371908e1ffc45c4219806a08621b2c3470f550d3614c80a282cf20f40b388be869702244624079805221141a6807907820d2a1a6c83d02d61f3a1a5c5fd108507061a58768834306bc3c24079908a00a441e883500f207040988855034104ee61988431892312c6208c430f4a30dc17a813a80ef211c40d8076865b211c3f984c4805321140148841065a0d342a381fe869b211c01483b110890cb61968845069a00a442083650a8e1fec33487db0aa90d960148841120a211a1a6c8450052210441f834d045a1e3a1a6c029108a210441f876701021e3a18bc2d3062d0d0e5ac87c6865b00a44208843108a0a8a190c86510e21b2c49582d318920c5e051838f05310bf61bc86ce85e70de461d42eb90621b3a16bcbc717b10b565e286c2856f166415b400b80160ada169cc7907210b0663c8320853331e422f429598f60e4213dcc7b064109c663d845e84d321e42ad401380262242100c299108d010e021883c808f011c41d41ff854a10f20f8c96f107906e60458710817f02fc2d641778a8220f20a5c585108905261518844811303dc044412f8d2e210a093c7e5029503de07c858a805300a4422406788fa1b0202bc31d03fd000e179878d06fe000a014c05700ce00a42eb883680cf0a9415188471086151c183402980ae00a44238547060e210c2df8836805300a441a80570fd621e415e82bf0562210c03388370242173c05c80f710f20ac44218057106e019c01488350e1a19942e781210c3a1fac13f803506320a2c0fb87430c0e192436881490cc6049c20640f78c3a1c3413f8035063214ec0fb87430cda19242c086630bd5015e02b8335051620da02bc837024203dc30e8029106a1c3441f8385006a0c642df880d0e86019c32481490cc604bc41b8319107e00d4406812101ee18742df8067005220d438687430c920524323838503ae09ec15f822b0142015c0f8854304021f9c2e582c0825f211c3ec8553084605dc1f940f7908616fc41b405788d20d32021c8170bce16f2014c0f7106e00a44238547060e16fc421402981ee20dc2e7802902421fac03d8057070a09fc01a83190b7e010c0fb884300ce187437688790e8604bc324896b0c8e198c1528487017219943688750825f1bfc43d40f780ae20fc07b8843106e00a4097805b0a5d04be42381d50d06186418d40f78b7e20da078c3810ddd015e097883b01e201dc02b80f7106a0ac418b806705a503de0788057107604bc03b804380860afc0ad4057907604bc078807700ae0bf441d812f01e201dc42182b080ef211c3ff84c480af03c441d80f7106e048402b861d100609fc1588879006a0c6403b81f70e86199437f81d90cc6219a07bc843056103c6097883b107e03dc0dc88350bbe03c441d883f05ae1f5427340f19086019c07882d3052906e613d89090d5e1f5207bc83f04f604bc41d81b901e2015c115826904e220ec0dc812f01e220dc02b883f045609ec13480f684e309c4249846b098503de090861d06360ac418c87431166191c26e80f6837304bc41d82d5106a06e442182b08373) (ReplayFast.packedGroup 6 0x2a9c2368ad316b21f444e98ba9137a062c12d8a4708c5062e5ef883f0f9230c428e86ab10e20dec1788329177a2f020c0c3ab03e9045642282110426098c3d980b6800b20e44de83df151e01f4419888d09ee0a6c2f48b59154e1a9c1e4876106ae1f1c08a81d3106e291c41f851d106a000c5ac89bd07be2a3c03e88330fa2274c44684f705361a9c2f48aa70ec2295c1e483570f8e2ea441c8005035e019c42282bb022a060442382a5183e1f2461885050dc6062c5ef8ad30392118c08486aa83a721046108837108a000c41a82bb07ae1c343cc861d0c922d645b683c1107e14744198411175204a43e485f5186221e41f188470246136c26a87fb07021f6c33488e1016623d427289290cae1de401183b117be22d43d38067115a1fc4432897d03661aac49e8871050601c416181fa8303000c3cc883505761f2443c893b186220fc41c87eb0a0a2d645b68a8f137a20cc3e889d3111a17a4553876107be01f427b8a5707920d5c14d86a70f8e187438683c10a3a10445d487fb070219a420d80d1025e163432b81af0f4e24a414e88b500ce2f7c456897d0d5621c41bd8181000620d43e4812f07ae1c34422883302d6002407e83ed089506060388c1f058a1d040e981fa822b045441b414192b6076a08ac83f1072088c4228833106a20fc1eb870d00061e6430e864910720f0420884af0fd605ac0c583cb022a2f7c378866508a21efc1d682fe822b20e40c08003106a0f0441f84af02d61fac41983d70e1a1e6430e8649057612ec3fd866911520f2c0f6845f022a03f41f6814083032b4c523883f0a3a2ef454789bd106620d43e889d3111a17a4553876100062d641ef807d09ee2ea441c83c100461e1414d86a714ae0f241ab87c70a9e21c41bd87790a0a118c00f81810ce60bf41c482f304f6028c1a582708447210411185f5108d088e42280030ff619a41d085f50ac9062e41f88390fd6211418c883507ae1c3400187990c3a192441984110b92014c22785e1072e10c409f87c90e4a062c43c829d0b4a21ba038c92b05d6088a019c83308a221144ca80330326203436e8070858320fc208846b052e255c0924225854e2112111c34b05820d320c6ca8f154e1d845b6883b107211cc3d3818c80472644011418d92fa088c11280eb031a0da21e9c2a710890da6084897d07a616ca1b0c8470cd221e42ff408b8252009c37282a701160da216bcba902122f0416b887105ce0604178c9930daa0b4c051829906960d8417887a288372a9c5238004835317bc4224181975204245e081808243211418c81210e8501ce150890c80e3127420d406f80de01cc038865500a606a2011c1af08f2008a22fc8450006002445042f185e23082005c00b068f22341a34457843e254a16dc785082e147416d40db81b6130a0c0cba90301112638085e2887b032c29943ff88ba101433e83fe859716841654007800e20fa207c4770f590e46001861d106615cc3518690827b165c324813d0721067e41f87eb033d100e1e284b8827f20cc1e7868b0502255c38788ad0c9207dc09f880487d720fc3f5893b07590f1e37f875687872db44bf83c6864320d424d83ea84b7032408b41dd8a3a0c820c0c18101c2096a084cb6d0211063e41986f10502155a019c033132a07740c74181975220fc194818104b72db412d41db8c26076a18ec833073e1ea207ac837063a20cc378841100061b8446a80f50ba2040c29684f509f103d641986f10dc211fc0d980f484e720bc14283c30f61007e5b689bd04e6007c4bb4021804203ac30b43ed837e17843ac43cb81c2117a1afc3df111a182c3d58aa706be11942f9843b081d0f1e5ac828c86ff2d64148436d97be26a44c942db975625f20f6c83f0d6607b436241c990e20dec36582950392028a16acbbd05a90726495834b04e1066e0cd8842802707241e58b6305b50036006801286c3312c24642c198920b0213dcc4904f50d2e624848c86872d8c3e5429598a20a52169cc5105a50b5635e82d486570fb435f43218d7a1b0207bc0f7078d0a3614687d285230a345d941a183420d2a047c08f107909f622b8842807b00f441a410185620402100c45d089106e61958402803b0074423401784560802008c011002d005600a81b883432234266419186da0d0a09dc991028e0d0a095c6650b0d049641f87eb1299046641f88330de2199422e868b105d03e641f87eb0cde193a056ca8f137a291c07c8a99106e046441c40039086000c42282b0800f181442f40039072210c00188410925000e4228843054621e42598ba909562b444198b59137a0f7c52380f90c160adc219884306c2211c2a385c9108a129c04789d5106e16fc52b84d3087a0f1c4c887c708fa0c640a5812b024a307c41f87db082219a428e8bdf18a21254619887706e222e4408881710762a9c3f981c7155e11cc38c8b610d82219400188450632052c09288470cd214745ef8c5105260acc0468bbd052225c413387850d6209f419080070321000e5b68b7503423104621848900321e941bf80ad0fbe169c4c280030275068636081a08967129c24a884304ee2204114822d106e12c642283190e62052a255c8430f9220da253c84506c2211c2a3843e893322d44d74495906620d41b088470b92151c421808f0f9220da249c8450545023e42288330c02)) (q (ReplayFast.packedGroup 6 0xddc38d4041807e20ec0b5884502520c443e6833100de21e442081b9061220cc01682010006001441a8703064201040168835106620ec0b5820101be03f41f640418e160a7430a882b06ee21143e6833102520c4413b822b01fa1a7c1378367051e09e201fc03f1076210442282b1015500fe41b8839108200b40b58879108a0ac409483190e860104477883304020afc15e8005127602ac05f837d008e054c0a8817f00d600fc37f80030c3a0f3c04481d907060fec0ac403f80ae00fc04b4047908a0ac442080ab0252000c18c874310f224ec01683c7107205ac020883304020afc15e86ff0c3a00141be804700061fd440083c70dfe1874419811b079e04f432f863703b2101432d874d050a1bd41c184db10a60fec0e8404780ae06ec48f8095070619e40398285039a24a426083d9086e09dc3d981fd0a5e08840348046817f2114158887900060f1c37f861d107218bc26d86790112219a04bc3a70a5d022637f80030c3a20cc08d813d080a24a2039c845000620cc1ff844d083e09a202bc6ff000618744228833106a0c841eb8269053a25ac26d880d00e60732020c8330402000c0d985c90d26069441a81bf078e0f5c168852b017e10a4279402d908a00142618099012e14ba00ec01d005a20e441b88470fb60392016c057108a00b40948836805b211441b8319107221043f5801d005a199441986f1082200140018089004e0ac41828309008221e415e82bf0a5e24ec0f08243049e02540b985d3002a189427083ab107601ac345880309be221c1f44089908a20dc18c883910821fac00e802d0cca20cc37884110006187437f8743060a052c0208879057a0afc0f080950ba602e41d5840f0366172425f8088816706cc2e48692811302ac41d401d805a20e40448837106a20cc42387db00061fec422845102521f343e483a10612007409183db102a203c05980f510820eec05386e103661fc2053c003093e20ca044c833005a199442286f1106a114441c8411000620dc094805710820ac44778309008221e40f0835b1276266c35983ab0ab2037c34585f11145015e1528844805b001441c8845091600b44d68011012604dc090402d906e04542eb8005106e04540168bbd0b0626f44e98833106a1f4444683df151e01f40018839014e211c3ed8879003a048c47a814709ee264452380890ff60be455383730ef21ae428e8a5708c60d0c1958124805b2114094848b04ee17bc016809900ae188c102842e824b2ef42c1800317be14744208c1f0a0a21943e48c3100e221c43c2888316b2032208ac003106a20dc05388470ff620e44228129063221e417c883b024602cc33487db0902001424588330822187438687430cae04543f782d90e56108c0d9809901a204f40d4890a822b000c41a8837014e211c3fd86690c3a195c4de89d310661f445478a47011220e43ed884502520c6443c801d024623d417c8aa706e61de41ef807d111a13dc4c88b6d029e1d0c38681470d7220ec002827717be295c1eb84630c921f243e6897f07862d640f782dd1862168c0ee801f03320dfc31e84171082307c43883630a0a01c2053c00501fa130a045c08b108900160538839022a0012090c847108a000c1d088850245045641b883f108e1f6c07240f58006211c04e86690fb619d4247844081cb000c42387fb108a18b41b040b780061874419868b12da04f2053c837000a20cc41c883f0822024c3c387c90f9a21043f580a7031e0a4c095881e814f21143078879127620fc41c87eb000a024c0948833082202ac41d816b132e13844af8119014e199c33683a3052e256c4908390814f000c30e883f0fd620cc42283190822029c141895b12ae02dc387802d03ea1dec0fb40a78006187441f87eb10661044092882f052e04fa002c839106a001405380e5108a0cd43e6883681cb20dc42281310f92211418c8003108e1fec41f86690c3a195c38687db106610441d081210306048c17c831501661fbc41d8199084606cc09e83ab053a085431440d7907e20cc2ac8180814f001406b8833000a20e441f841101ca19b448288410fd620d41eb80030f321c3441f883301fa050405340e59066001441c883f120a21043f5886f014f241442088450262138c41a83d700061e641ad883301fa21e4053893b118d001641c81151082062c002883f1066211c3ed841111d21ac4422883508a219a4378839f000605243fd83c1106e04a443c860f003a12043ee8447101e039426a81cf070e0fcc07a40e5906a20cc1d6831d1146037a002c11510820014422868d18622f7c41f818b108e19a441c87db00061fec610858314ae0f5441a83c1137a20cc3e889d3111a14745d483df151e01f441b8a470252003c3e68879044a17542aa8331003a0be424080e5097e02cc47a8aa706be1e0c0d68147015a0f2435c82f708c60d0c4d7806710ca01c44388bbd0f09062e422811510820a920c0c8050301045641b89bd07be2a3c03e8833106a1f444e9888d09ee0a6c41c8b590d4e20fc3f58a5707aa000c28e84111752183c3e488791276062c3e6883f10721fac4198411022a1bc4332881e822b001442287cd025203f408a418b908e11b418387fb070219a4569853f0a9613944c881a1154e1f1c38c83c900ce062c37880f904e5062e0018833106a20fc18388470a7e) (q (ReplayFast.packedGroup 6 0x1c540d1405d907e0174144883680bb20fc030805d004e20f42a3802b10821c7c3ec858880bb0afc02e406180c220fc0ef8385106d0186013883d0a8e00ac3be88408057211441f802b1086012423d405d8142075c1c288368093009c41e881b061e0204024883680572114015884710860ac2012c5cd103a0184012403b80762092015c02b107e077c4228385106d00ae421884500560ac2024c3850077075c258402b90821f64013883d0a8e162443c4027807600ac3cc802709be21141f1403b804e210405587c9106d00ae41b87c91085009e05988370176009c4768841108a20ec0b581ab010e04a447388ef0056012441f8319006a09fc0d58087070a07dc2898203007604ac23786f103c500ae41a802b01cd009e05d85f5107602ec0b58837035621140438129034e06f401387c90f9a20a40248393057e017419c833b020e041205dc847017620fc0598547017e048c43c40bf90861f2441b40bb816602ec423808702ae07544208289106d02ee42187c9106d02ce41d8845010e057441b40a5836a211a04ec785019a0b6a04cc83508d2070a04bc03b0049025638183d70f3218744948652812707043b2407d82da0a1202fc72907b900ae0298845050e06ac01a88ef00be00d401582091019017e297805f05c201f41cc408b92661484186893680fb121405d4071954e01c441d8a57041e0c0203cc97d01d60da201fc03f08e501ce523846480e3295c4d88775094a224a01fc03f0f3a1dda037c37909b100864418021051901064be802104b5009e4228027107600a40ba8836802b211c338802d013a0052013c079108e14fc013883f10f20dc2019c51d0d55009e4228029004e20ec0ba8836804f00cc013808700f21d9c11780408067210442280330546210a013c0331086009c41a8845026201e44238029010e18ec41b8175030a058c41d8841037e19ec38187ff085a01bc37383f680df211c33d81ca8067009c41a8845026201e4423802900de01cc037807100662102039c0870f9e059c31d81690ece062437d822f0e1e0a7c3fd843508520ee42ff87d9108221143c7407180de211401481df0626215c42282a7111d01be01383c11069010643c8016807f274c06380c1106900ce03c88470fb219ec422801d121e19d200ec01d108d00b6423867109ad009e014811d106d00763ec8440802f211c3ff8344802b15340524005800a000c00a8847002e20cc41c8859003a02741dc401d802e000c26f80151072001417288410292168c4234005802e00b4002883301a617a200bc837005a26f41ef8a8f00fa223427b8015108e00fc41c800310f20c9c40d8ad313222a9c3b0883b002e022c1e48779028e1ae40138c21005a20ec00a8003107200fc00b884710f20c9c40d808b106a2b4c4228149186200745d5800516b21a5438c83bd006616cc064825b05aa105c1b1806f000a20cc01f883508a220e400b81df108a0c4c24e804080df096417d8071032e2ef45e0404184ee1b4c492847e804f20cc016883b002a000c41c803f002e211c43c83271036022c41a870308a20c84422860f0f9a04a40a4800503be0c4c3fd87d912761f741dd8559053a010441981b309c2069422980268083082c0af403f908a005c0168005091600fc09c85ee807f211413b84c707a60aa42ea842f040608fa013c1bf01bd005e002802d1076005c0018839002a211c42080d30c321c7c3ec87fb0fba2114049829303e2067409c839a802f20d441c80150006211c3fd88410e3e1f64013802d000a005c33d809d0882152c4508929098201ba00bc83b108a00fc0208017025220da00bc84100060054423871f0ff61874319876f0f3224ec41988350b1a156446387c11072001401687d904ee0f5c38683050422082c1368267045e08a400b8453013217fc35688670e9e1e7c0fe8849037e17b42ed8503034a078401c83ef03660ea423f82490ac209841c5406f84ee000c30e879911fe246c41b4041908a0c6441b402d80061e6400a8847008219ec01687fb1072211443c8737064e1bfc001861d0dc6089a020c06f0082001401688450626000c30e8015108e1fec00882770126122c0ab8323026e1ab43cd84c70e86121c16e838d048e18f41e7864880df00544238041106a20cc41c838100de000c0978929057501be002802d106e015e422848b04ee1bdc2f74041805a2114151402d8006005442387fb000a20e4420871f005a0d141b58156805b210401f802d007e2a9c41d8015108e210441c87d9183e2f7c02b8041106a000c423871f0ff621144198799025e24ec2d182bb07ae163428a84970846044c4d240419862000c423871f0a0a1fec3cc893b0b1a010202bc003002a211c38f88390fb21fec00288450126055c0ea85ff073a2212020c833096e2a3c4de888d0ec20f7c03e84f714ae2db400e8bab1072274c46383c915a60d5c3bc8b59027623f40d787a705aa21940388871082e042441b8a4708c500fe3e48836805b0054423800310721f64220809d114218dc38f867b0ff618743cc893b10d9009e423854d0d0217fa00ac787002a211415880ab1081005641b883b02d6211415f82bd007e00b40028839106604a43e682010082025405980270a5e0e54034801500c6001441d81bb108a20cc108820b0426203406c80cf09462012023c6770e16) (ReplayFast.packedGroup 6 0xf044264025804a006c03183c1106901b642282be80c705e40154025908a009c41e801b107614e44218063108e206c36b806d004e20f4031801b107601dc013883d00c6211c40d8843003620ec41b853905120094037884080ef01dc41f406d906a0cbc1f2870880c7210c453402b804e20f4014802b0f32006c41d80631082020400d8063004e20f441d802b00da14e41fc8841108a0a92040c081010a211c3ed831b07ce20d421383c502160ee41714085908a0a92040c841107e0a2441b407b8f3220ec26f85dd0a7203ec049807590321122036c837006a018c42088450c8a20fa031c02b003601b418d802b004e20f400d806280db0f0441a406390760e0c3cc84df0bba14e405483c70dfe107430e880310f219e4142892902361834212405d90ca21c402dc6cb008b24ac14a80448057009c00d883d108600ac02d831b04fe20ec132846b0eb9016e4228027003620dc18c883b108a20f402d881b108e0ac202dc83d08d214e444e814a805720d418d8843108a009c41e801b0056016c40d88470561016e41d8835108a009c41e8837063200d42ee853908421bcc2de889d103a173413f807b012d00964228027107a20dc18c802510360ac44234025850e009c41e8837006a177429c84210de616f444e80250d4900ae00d883b10862114013883d11a211c429c810080372114015805b0036211c013883d0a8e0aac091401b803609fc1328081010a14ba02dc843003609fc36382648037006c4224045869609c4051401b804e00ac022805b003620d402e884708b5017641e86eb08d219942a3881b0fb6202c3a9401b82f2006a02dc0450056016c0bc801a80b7210441b8319009e20d201fc027107a00a452b8a4713a626c4403883715a200fa027c027107a1bac37e8735004e20f4375870308d200a41c187990c3a1bf449483d7080609fc086402d8f8e264405583648037006c01688470549012e350871a803720dc015804510821bf4013883d070600b4423801b0cca0f1c37f82850542102442087eb00960a0440f82bd0e5d013642086fd004e20f41c18665078e1bfc13f82850812012e30e8319006a21043f587990e7a07dc0fa81e1115a0eac05c8878805b01140158027107a00b4013883d008a1864420402d9036151c01682a4808b21144218045108e0ac2022c027107a00ac2a38843103619c43844031804e20f440d85470ce2192c02f882d1196172c2e281b30fb6179418c80350d1e0cb43fc827f0e7a0d240f08063076607d43c986990d3a267404d8576803721140268027107a013c41b8289006a2034420821f0706012c41a801b0a8a025200dc837006a012c41a8027107a01b423a828700560134412824f0bc205dc0d980af0162093402782890036016c423805d1032204c23481330e06022c0b88031014a0d741ba804480db013441b8035101a009c41e831909fe082c182405d804e20f441a84690bc221041c187eb03c20c6401a880b0b7a1bcc39c85cb028a01b408182af064a1c0c25c830b06a9016e41b82891082013c01386191079012e026883700562094127804f004e20f43e1876d0096211c02d8874809720f440d804a809f210c02e804e809b2114013883d0052013404c802b009a021c47188410dfa009c41e83830fd6211c41b8319006a016c43c82bd057e14bc03a829f08ce215c406828507b207841278409060602e43b688f10f321bfc30e80bd12d622b40b24087906e0c640268035050e00ac013883d0a8e206c34787db0ce200b4203804b0366021c0158027107a1db41278824810f20d42f080a1124e1ce4150852f01861422026c84510860134027c84705610136013883d0a8e206c01586710e11012e41e8547090600b2015c02b108900fe553803e805700ac41f804b106e00d4412880d03ae20dc00682e90e5d012e013883d017620d40158837107e00d4406821f010e0a2442083830096151404a404b804e20f441f802b106e00d44068319009613fc1058304809720fc0158837006a2034013883d017620d42f080870166211c05f8813064a1c0c234821f051221041c1817708ea022c1508094808b20dc01a880d04360c6414380f304320ccc076804f009a012c2898143008a061a045c1b3004e20f401488350bc220dc01a880d043e20940eb81e10512210418c82870e621cbc42585cd06120abc061808b0616110c30a86310d3a194205fc027107a20fc0158837017620d401a880d063210ac27f820b060902ee41f802b004e20f404380b3108e20dc3e1805b0a5d02ce2a38619108207fa043c02b108620fc059805d010d02ce3fb883508f60126013883d1136012421c8100810f210c42382b080bb009c41e881b0a8e210c33d87088057211402e883f050e021c136870f004e20f418d830f08d60214040802b0166211c29740b3804e20f441a83d70bc2146c3cc88171022012441b828910821c7c18580d0810f01743718027107a017440d883f00561bfc30e8027107a00a43cc864707b2211c04c805b00f620dc233852e80bb211441f805d108e02cc043805d11c502ce1fe830e814320f4383842a810f20fc015805d1082009c41e8383010e151441b838503c20182043c847050e20dc01a838500aa0c640eb8837004e20f4014838301320f1c33c807b00b61304398882d05de208c06e4061878e)))) (q (q (ReplayFast.packedGroup 6 0x20cc22988350bc217243e88a5707aa274c5de80db17be26f41a388a7186222341ef8419136a202455387ab029a307c039899108e61ae413e8003106620d42f080df095213c42a788650d960a540518271069624ac438878516b21c6200ec6050171004e009800f0033211403680310579004e01f8837001e000c41a87031066114445388450b92204c40c85e10056037c18582a5002620cc41a8451000620dc0078703102620642f0830b01be229c42283190fca16d42d78879024e0c1404186ef037214ac30d829d003a142c30187f50ace157c2bd869d00761eda009c01308220b3437087eb10f2203410f8953127602e43c8868900321eda009c005001e00ac453827d106e20cc41a8451001e175c4228003005611d42a28bab10f2004c15283830bc2037c40c8813114e007402087f50e8a00dc0d14041800620d41e088330d42114438188131032178418580df053a00741be87f5006e23c4301864104560dba009c005106e003c2eb8003106a20cc3e889d3137a295c1a38a4701ee211440d82a500560e0c2288703102620642f0830b01be17241ea888d07be2b4409a8475029a26441678aa70a8a1ae443c857b0026132c14e820d0129004e41987d1137a20dc00785d714ae0d1c07b8991108a000c1528c1f0a0a229c61883190b06187c2bd87e10ac615740f08a8f157a07e45de831709421edc23185310f220d0c009893b135e0b544be809d09e2012201fc005107900ee1298630806f20d42f08003106613bc1e887b704aa0e9201ac83f0fd6003c419829d075621bc30482390a9100c611580d48057211442082a4803b0874001400f801e001441e400f8006211c3fd88330a8e00ac00e8005001d0076420801d03aa1f64248822f0d0209dc132888100a61bbc41a402f9066038421e400f801e20d442388330b92151c2278043108a0c4c00187fb0b7203c430085e11022186c275872d117a049c488862f014e142c2af400f800a211c419868f005600441f0800e8057211c2a38003107e048c43c40299082307c3d2805a804f105c02e40258d5220f200dc363008900663fa82ca802f2a9c5b6876108e61e9c020400d804a003400b8027107a211c2a3868d1086048c43c4017908a005c00d8025108e1a0c013883d108207544218547106e00d418c843f056a0acc3a3827f04ce081c0fb400d907e00341448836801b20fc422801b004a211c3418027107a21040ea8843106e006440d800c8033006c4228025108e1a0c013883d03aa210c2a38708801b003401d4017803600944238683004e20f42a38845002e20dc00c883f0fb600a43ff8554805300a4013883d106e21140188017021e006441f851d177a009442385470056048c155402b908630cc0174029806220dc422801717be00ac6108019107e14745d48bbd004a211c013883d0a8e00a409183a080532d64013883d01fe2b4401489d5100e0d944c887c70a9e2194553883b004a210c61982ed0d960b4c0518299069624ac438878500462a3c3b04031804a211c013883d0a8e211421f402b802e20dc00c883f0a3a2ef400d8025108e1a0c013883d03aa210c619802b021e00bc41b8017003200ac00d8025108e1a0c013883d03aa30cc421883f0a3a2ea45de8b59004e20f407f8ad10052295c4ea880706ca26443e3854f16da23f4422883b106a071c01a82c917be00940d88a4713620d443c2887105ce0bc4194818d178100be01784b0805720fc00d8025108e1a0c013883d0a8e211440d83790062017c41a843900f9006601a86451089005e00d8025108e1a0c4208019002e21e200cc837003600944238683004e20f442081d51866210c5de8547108a00640158027107a0094423884500361a0c0ea8843104a014411684b0805720fc28e86eb00560e1402a805103ca079c11e823b005f006c017803704fe2f7c5d48aa71076211418c8025108e2d64013883d00522b440a5846f0fca0c7c4df80b5111a0d1c54780c506ca04ec3b089d3007e291c2a7802300e20b5a015c847107a206c21c809e80332db45ac802715a220f40148a5713aa201c1b2899111fa03fc3e38835108a20dc00d8025108e1a0c42081d51866210c60f8bbd0032006c01288470d06009c41e81d5108600ac008822d0961006641f8ba90a3a00c42a78bdf10ca291c4d883510f0a21c4178892b06520e3c5e082d301460a641a58c41188600643d282f502221f7c122402b804a211c3ec801b0d06009c41e8547108a206c1bc85c10e5220b42dc882504821db2012c02b1082013442288370632009400d88a710860164027801b004a20dc4228035107e08cc118880d04161cba02cc84500da0c6401a827f046e08d43a381f70e5e080c237404d908a20dc01288350f8601b40ad40258036009c41e8029004a20dc11a82370456211413f803506320e1402a8063005601b439781f703ca1d1c02c81e908de0cf4032833880572114152402580ee20dc0158025108a0a940264077908620dc031801a8083010403c843b123901be4be83cd022d018e1a7884480930d8c5e080458d96065c022402b8456006a012c01b045620fa00dc02504fe00ac1358835003601bc012802b004e20f400d883b00c6211c03b88450056009413f801b00c6211c1358835009101de41f87db068221e2037c3c11085018e13f826b106a) (q (ReplayFast.packedGroup 6 0x18aa00ac0030f3224ec4198835002a00ec463870d0e1621bc2d28414802b20d4386802e8027003c26189ad00a620d400a88330b92004c4224015986200045b68003108a003c4d68835002a2d64261805315a2274c4198a5707aa08ac13b8899064200ec05687a70c3a1e641eb864907821d7441b83190ad2064c422800f135a20d400183c10986014c00485fb183e26f41ef89d310661f44446860b056e209c0008ad1132206445b68b5911fa00ec2548aa714ae2f7c54783c9148e00842d9801f05aa0a4401340098002211400188330012151c0784015908a003c4d68833106a130c029822b04ee22642e487ed10820c84009800f135a20cc1158277113210c4035800300761c2c41a83c10f32187441b887905160ddc22281530a1a012a009c89b011d003e007883f000600540098841108a0a9200ac847002a206c002883c8027004c002883c8027003c41f88330cca1fac07c800100060f1c478817a801f20cc007845d000a20f2007c833002600140074013908e0014347400f8002000c3cc8833107a17240078099005200ac419868f002602ac00e40138002003c00c8833107a17240018799070602241e38679108a187400980ef0a8a009413440138002003c00c83d7106620f42e480030f320e0c04483c701321a3c5688845106e0c6437f861d0e3a1c540308285086e09dc5ac827503c218140f98bab04b22a3c4de8a57001622341b280011322064455387610046019c4ea80030f3220dc4228833003a30c449d84b7025a005c20b8013183e0a92009c0030a0a004c00d4029907610744da842109f6204c044871d00f50096285851102ed00764228594803320cc41e85c90002000c3cc838301120f1c33c8075106e1bfc30e88450c8e07641fa81cd12ca23c420280ef10261b3420983b500720944406896b053a148c29487e1036d003e419883d0b9200040018799078e187442287ed10820e0c33c8089001e0fd40e688f101de09a4286851502ed004e5de8bc0801f20cc2fe809080030004002883c8003003c00088410be90006419800f0032000c1c180011262113c11c883505260b02000c845001e004c00288370632229c0368001007e0af2000c019107e1fac00183831066104442285c9000220d401d833f101621e409383a3127621bc06b4019908a003c0098833000215d407189ad0efe20d419f87e5106e0c6410883048027006441980130816003c422883f0d6e1bc4332852510820a9200cc0131066117400780190051004e0078845002621041524013906600040098005084220ec01285450b92117441f86e1106e104416681eb0cca1bc4422831901f21fac0f189650e6a04642e3892510160d6415c821704ba06fc12f803c80270074419845d00261bc42e484110d1620dc166800f108a000c47788ed108221e440681b908ad0076007883308ba172400080130de210443458837059a21140018025054a00ac2a2880d043e254c00e880b003220d200ec7eb000620cc38a801d12c9004e5d5802d000a211441b831910f2003c2fa8841137a175c52b8c1f024e229c446883300020f7c5688421029a0d944c88b590d2a1f1c00c883510661f4455380030c32141452388d9186211744de89d3007614ac16782590a021c645358067066e2ef4009402d800a0004419845d001e0cfc00c883480271e1412d804880030004002883c800320dc007883300da004c0008931089e08d401f88348003003c42280350002003c41b8013005a20fc422806d10661724205831900061fac1c18031007e0af201ac841054900c641f80e90196038441988350936035c27783a2805b20cc2ba89ad0efe1c3c19040138002234441985c90816004a014c833106a1784206401380061b4c36d86df076a05f40b083be8003003c422800110820a92000c833002620dc0078005107a1724036883f0822000c1c18031005200ec01f8001046a0a5c0204029906e003c4538845063200d40148879024e24ea014c013106e003c01a8031005200dc43c4029802620dc00785d7000a2b444de888d14ae20cc41f883d006a01fc1b289910f3a00c45ef800b16b210cc453802d186214745d48845106a0f5418f81110e32019c1528ad1137a2234419883d00fe0d944c887190a3a307c432802910e22ef43c2404191020a0c345403f908a11842a888db126900ee4198835089e0ab201bc84500da0c640dc8305057a236c2304035802600c441b8005106620f40018383107e1fac208884506320a744a983ab006a21bc10f819f052619ac33383a3050220d439a829707a207dc321887e806320fc3f58833106e003c002883d0b92229c20888450632000c46886f10cca1b844748813103204640f1868b032a12b412586b509aa171c294821f0d36167416f879107d61ccc1634013908a003c01b8837001e211400989ad1066130c229883501fa20f42f080df114e0c6400183830e1600c45d5803b09fa21e409386c90746071449d87730a3e095c4a9850b0fea200412985aa807720cc0188bab000620dc0078845002626b42618453106a03f441e85e101be17241e082770456229c18c86a1083209f4001870b108a0a744a98615043e07f4126840106b900de42082a4806320dc007884500261dfc18c80310fca08441824031801e20dc0098845098603f441e85d7135a) (ReplayFast.packedGroup 4 0x75442082a28023003c41f82770012211c0018013110208bc0ea88410021004e41f8837108a0c6400088350e1a003c13b8009108e151c41985c90006004c42081df00ae1e6401d839707ae232c32c819b053900560ef8845062609dc00180010c3a0052008c00100061e640078277108a220411780110c3a0aa40468323071a22b411f40158c9219643cd863c802720cc0048847106a0e040018547001e0754341867f061e014c3774009908a0ac442282a5137a005452b8a4709a620dc618800900260014568800b111a2ea441f800f10661724001861d07be210460f850501562d644138991032200643fd84831022205c38f8633095a17c4140835311010066007851d00022db44de83df104e264447e8351002f2f7c033895517be0a540518271069624ac4388bbd0f0900260098015000a2b444de8a570016223441f851d1752003c5ef800116da0f7c0018833106a274c01d875d07aa1f441e0839700122a9c413807309522d644c880230322019c41b84730f4e291c037803310e20dec3658295014609c41b6834a802b211415880150fda210200ac001015620ec0018799002620fc3f5883301221044422800f0b92187441b8879051601b449d82bd02a6054400a811f011a0ebc297816f016e1b644ad8069074e1c3c2f8804702c2))) (q (ReplayFast.packedGroup 3 0x11540aa800f1862004441f84110a3a2ea45b68841183e141438a80ab12760e0c5ac8365052e0e8c4c88007032223f435b8499002d00460088845003221041514011800a20f4419800908aa004c423800308b20ee400c8841001e114c3fd861d06460c3c11783b7109e1e64319801107e20f3c00a40198032000c009884710660024229800f1116075200cc0051079004e419800908a6003c26140098012001441e4011908a000c3cc8736801321140018009108e1fec2a3801108da19a43ed88410aa90046008883f0012004c0088009108e20d441b8845063220cc0a587c90fca0c7a009c00f04ee000c4228881045e) (q (ReplayFast.packedGroup 1 0xe42386690fb6002c00188470ff620cc22a8459000d002e002883c800f0ee42404001907a2b444de888d0bea26f4005800100061e64004883308b2) (ReplayFast.packedGroup 0 0x839001a0024008883f000621141588011107e002400180050001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000809000000090000000000004000008084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000809000000090000000000004000008084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000809000000090000000000004000008084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 99, 122, 172, 175, 204, 207, 215, 234] 0x40000809000000090000000000004000008084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
