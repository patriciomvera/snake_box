import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12f8ae)) (leaf 0x17e2dc53837)) (.fork (leaf 0xae14c23817) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12d653278)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x14622c42883) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11562326a)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1e43a855) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x150e9a28c)) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x10a60d264)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21a433849) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1408d0)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x122e3e272)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1706d929e)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xf45e13c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 54 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x104e02262)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1d232454889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13e8cc)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x14a8e4)) (leaf 0x42004)) (.fork (leaf 0x15229c51827) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x134838)) (leaf 0x1171bf)) (.fork (leaf 0xfe1c43786b) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x145683286)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x128649490)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fe2043f83f) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x188f0a2ac)) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 24 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 34 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1015fb260)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe1742d853) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12fe584ae)) (leaf 0x1f23a464869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x118e2a26c)) (leaf 0x1da344668cb)) (.fork (leaf 0xea1942a835) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x148860)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x10c611420)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13f6774ec)) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22644a889) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x125e44274)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1538f6)) (leaf 0x11221404805)) (.fork (leaf 0x17e2bc5388f) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 23 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 29 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 26 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1328b4)) (leaf 0x1f22e454899)) (.fork (leaf 0xea19431845) (leaf 0x2023e4708d9))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x134e624c2)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1a626c4b893) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11f63746c)) (leaf 0x1b235469895)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x14d86a)) (leaf 0xc3)) (.fork (leaf 0x1622a4538a5) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1358ba)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc34831) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14585a)) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844e821) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x13c848)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021fc3e871) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xea15429845) (leaf 0x2b5)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 31 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 58] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xff5f725e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215424819) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13d84a)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12a22442805) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x116e2626c)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x133836)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf21c434849) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13be70280)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e25c49817) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x124641274)) (leaf 0x1f23846c859)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x1776e72a2)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762b45582b) (leaf 0xf55e33c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 22 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 33 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 56 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x106605262)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1822e4588a9))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x133e604be)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13a2344280d) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11de34466)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43b859) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x1626bd296)) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x110e1a268)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1448d8)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12964b494)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x158880)) (leaf 0x1322540c815)) (.fork (leaf 0x1762d459893) (leaf 0xfa5ed25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 31 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 27 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1035ff260)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xbe16c2981b) (leaf 0x1021fc3886f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x130e5a4b2)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15226444885) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11a62d26e)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x157ea8290)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10de14266)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14267d284)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17626c4981b) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x13b846)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021fc3b85f) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x15587a)) (leaf 0x11e22c0780b)) (.fork (leaf 0x1e2304588ad) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10960b264)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee19c31827) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13766727e)) (leaf 0x1131ef)) (.fork (leaf 0x16a25449885) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120e3a272)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x14e8ec)) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x113e2026a)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021c434831) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14d69328a)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12c651278)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1021f43c871) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x2bd)) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 32 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 44 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xfe5f525e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xb215c24819) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12de54278)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14621441803) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13683c)) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d432855) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1478de)) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229451885) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x10ae0e264)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x13a844)) (leaf 0x1c236464859)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x173ee02a0)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762b4558a3) (leaf 0xf4de23c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x105603404)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622b4548a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13365f4bc)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11d633270)) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f22043c877) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x14b866)) (leaf 0x54028)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x10fe18268)) (leaf 0x1822fc588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x146685286)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744681d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x128e4a492)) (leaf 0x1c2364688a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1578fe)) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2d459833) (leaf 0xf95eb3d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 24 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 31 2 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1025fd260)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1306594b0)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14e23c43883) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1378be)) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1e43b837) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x1576a7290)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ca2a452885) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x10d613266)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43582d) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1428d4)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22844c819) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x126e46274)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x154878)) (leaf 0xb21240c809)) (.fork (leaf 0x1822c4568a9) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x108e0a264)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13f8ce)) (leaf 0x1131ed)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11fe3846e)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1f43d85b) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x1696cb29a)) (leaf 0x6604c)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x11361f26a)) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c437831) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14c69128a)) (leaf 0x110a1f)) (.fork (leaf 0x1c230450891) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12be50278)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc38841) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2b9)) (leaf 0x1c628c31823)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 31 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 44 5 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(start h 4 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1005f925e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf216424819) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x12f65727a)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x117e2826c)) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1546a128e)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x10be10266)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434849) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e6754e8)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e25c43817) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x124e42482)) (leaf 0x1f236464859)) (.fork (leaf 0x1fa2043e875) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17aeee2a4)) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0xf5de43c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 22 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 26 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 40 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 33 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x107607262)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f23a45c8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1346614c0)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625c4a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11ee36270)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f22043c869) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x14c8e8)) (leaf 0x60040)) (.fork (leaf 0x1ce2a453827) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x111e1c268)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x14968b288)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c23045089f) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x12a64d276)) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xba15429845) (leaf 0x18ff182b0)) (leaf 0x13225c0c817)) (.fork (leaf 0x1762dc59833) (leaf 0xfadee3da))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 27 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x131832)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2981b) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x13165b4b4)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15222442809) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x15b6af55c)) (leaf 0x2023e4708c1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10e615266)) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x143856)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1422744d895) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x127e48276)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x1857032aa)) (leaf 0x12223c0880f)) (.fork (leaf 0x1822c454831) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 34 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x109e0c264)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13866927e)) (leaf 0x1e23b474871)) (.fork (leaf 0x16a2744a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x121e3c272)) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14f86e)) (leaf 0x7f07e)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x114621440)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1e220438831) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14fe9828c)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c629c51883) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12ce52278)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e438841) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x63e)) (leaf 0x1021c420831)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 28 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 45 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(finish h)⟩,(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xfddf425e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c29817) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x12d6534a4)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12621441803) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x115623444)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1e43a835) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x14785e)) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10a60d418)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21c434865) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a66d280)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12363f272)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021f43d875) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1508f0)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 22 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x105603262)) (leaf 0x1822e45a899)) (.fork (leaf 0xba1542681d) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13365f27c)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x138840)) (leaf 0x1de3446788f)) (.fork (leaf 0x1f21e43b875) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x15eeb6294)) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x10f617268)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x145e84286)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744a81d) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x128e4a276)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x15787e)) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2d459893) (leaf 0xf8dea3d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 27 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x101dfc260)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf61742d853) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13065927a)) (leaf 0x1f23a454869)) (.fork (leaf 0x12e23c44887) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x13783e)) (leaf 0x1da334658c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x1488e0)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10ce12266)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf61ac3182b) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x142854)) (leaf 0x1f23a46c879)) (.fork (leaf 0x1b22844c889) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x126645274)) (leaf 0x1f636c698cb)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e6f52a6)) (leaf 0x11e21c07807)) (.fork (leaf 0x1822c4578a9) (leaf 0xf6de625a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x108609264)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea19431825) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13f84e)) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11fe38270)) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x14d8ea)) (leaf 0x64048)) (.fork (leaf 0x1d22c4548a7) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x112e1e26a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc28831) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1458da)) (leaf 0x10f1fb)) (.fork (leaf 0x1c230450899) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x13c8c8)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021fc3c871) (leaf 0xd3da0246))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2b7)) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 25 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 28 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 44 1 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xffdf825e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13d8ca)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411822042804) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11762726c)) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d432855) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2a452885) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1338b6)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21c434829) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13be704de)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x124e42274)) (leaf 0x1f236464899)) (.fork (leaf 0x1021f43a85d) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1528f4)) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac5182b) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 22 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x106e06262)) (leaf 0x1822e454899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1e23a4588a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13466127c)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b446885) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11e635270)) (leaf 0x1c234466891)) (.fork (leaf 0x1f22043c875) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14c868)) (leaf 0x5d03a)) (.fork (leaf 0x16e2a453827) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11161b268)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x148e8a288)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x129e4c496)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x158900)) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459833) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 27 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x103e00260)) (leaf 0x1722dc54899)) (.fork (leaf 0xb614c2581b) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13165b27a)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc33857) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x157ea854e)) (leaf 0x2023f4708c1)) (.fork (leaf 0x15e2a4538a3) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10de14426)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xfa1c43682d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13b8c6)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1fe2043f877) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x1558fa)) (leaf 0xba1340e80d)) (.fork (leaf 0x1e2304588a9) (leaf 0xf7de83ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 26 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x10960b414)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce18c23827) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x137e6827e)) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12163b272)) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16ced229c)) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x11462126a)) (leaf 0x19a31442845)) (.fork (leaf 0x1021c428831) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1468dc)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12c6514a0)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021f438841) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2bf)) (leaf 0xe21b41882d)) (.fork (leaf 0x17e2dc598a7) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 38 6 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xfedf625e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf21642b819) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12de544a6)) (leaf 0x1d2394648a9)) (.fork (leaf 0x18a25444885) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11662526c)) (leaf 0x1b63346588b)) (.fork (leaf 0xf21d432835) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x10ae0e41a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13b66f280)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x114195) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13a8c4)) (leaf 0x1f23846c899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x151872)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62ec568ab) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 22 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 29 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x105e04262)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc548a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x133e6027c)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15a27446885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11de34270)) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc34859) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x14b8e6)) (leaf 0x5a034)) (.fork (leaf 0x16e2a453887) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x110619268)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c437867) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x144858)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12964b276)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x18c7112ae)) (leaf 0x1a624c29813)) (.fork (leaf 0x1762d4598a3) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 27 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x102dfe260)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf617c2d853) (leaf 0x1021e438869))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x130e5a27a)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15222443885) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x119e2c26e)) (leaf 0x1da344668c5)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1576a754c)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2b452885) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10d613424)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x141e7c284)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x126e4648a)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1fe2043f87b) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x181efc2a8)) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c4568a9) (leaf 0xf75e73cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 30 2 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 33 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x108e0a412)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xde19c31827) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x136e6627e)) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16a2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x139842)) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1f43d83b) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x14e86c)) (leaf 0x70060)) (.fork (leaf 0x1622a452829) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x11361f43c)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436831) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14ce9228a)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c629c528a3) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12be5049e)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2022043f871) (leaf 0xd45a1340))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x2bb)) (leaf 0x15229c14827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xfc5f125c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 25 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 38 4 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 47 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 28 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 35 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(start h 5 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1308b0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b216424819) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12fe5827a)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11862926c)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1546a1540)) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16a2a452885) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10c611266)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13ee764ea)) (leaf 0x1181f7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x125643274)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fa2043e85d) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x153876)) (leaf 0x3205404805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 40 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x132834)) (leaf 0x1f23045c899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x134e6227c)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f637270)) (leaf 0x1c234464851)) (.fork (leaf 0x1f22043c859) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x165ec4298)) (leaf 0x43)) (.fork (leaf 0x16e29c51827) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13583a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x149e8c288)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c23045089d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x2b3)) (leaf 0x14226410819)) (.fork (leaf 0x16e2cc51893) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(start h 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1318b2)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x13e84c)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1922a44c889) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11be3026e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x14a864)) (leaf 0x2023c4708c1)) (.fork (leaf 0x15229c51887) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e615428)) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422744d88d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x128649276)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x15687c)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf85e93d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x109e0c416)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x140850)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a25442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x12263d272)) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x14f8ee)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x114e2226a)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15069928c)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62cc51883) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12ce524a2)) (leaf 0x1d239c648a9)) (.fork (leaf 0x14621c42883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 28 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 45 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1e583869c966b2c1c34d4aed95da1a2a599caed0d112b06560866096632b0432f4aeb95d6193a597caeb0c992cb64f78638965716ec2b84b298b761532593c5bd04ce0a6c1764b2582a6169a591c5a1001e172c0084b2188de16b258fc3df07d62c760b385a8963710942ad4b19885a2c64282855a96330e6c1d28abe962f01f402e8207011d2c561df8b1387420eb455f4b1184ca09ac55e4b0f8b4e01740a84a0592662b2c49a4ac98ffe2b244004afb95ee1cd457d8a04961301fc04085a915720d3c5688aba95ef2bcc57b8b0895f72bdc57d870295e72c3457986e095ef2bcc57b86e4961b1b6436d8b0b80c2168c19f80670b412c2637f87150e2e29d437c4af395e628243684af395e62b143604af395de2bcc3584aef960e2bbc34f4b078d2e1a64580c0450b460ca402085a095fb2bfc57e878895ff1dec567877c95fb2bf457d8af70eee1d945828aff0e321c0438186ef0dc6020c36c4aff95ea2bf45778af3158a2bdc5048777160a1de43b08b030e9a1ccc57f869f0d622c0436086d10dc92c163b387650bde1c22581c7670eca1cec2f9873c96032bbc5798ac514121d9c3b287330e6a1c8439187150dfe2bfc34f86b10d821b4437086d90db6029c1ae85a295ff1c8c39087670eca1a5c34c80a906be168a57ecaf515fa1d8a57ac755158e1d5a57ecafd15ee2bec3a887530e761cf457a86e30e0628143998af98e4217c43914a05940a1c6257ac73d0e761b642f586da95f72bdc57d86e895ef2bdc50486d295ef2bdc56286c295ef2bcc57b86b295fb2bbc57e4af395de2bcc3504aef95de2bb43464aef95de2b0457586770cf219bc33886610c9a191c2e8864895fb2bf45798af715f628245628739140a1c6439b87230e421a8435986c30da61ba438186e30dca1b6436d86d10d821ac434f86970d3202ac1b085a2940b2bec5778aed15e62bdc5628a0914ea281457886e70cee1c04346871b0d421bf435986e30d861b4a57dcafb14121b5257dcafb158a1b1257dcaf715f61ad257bcaf315ee1a92579caf315da1a3a579caef15e619f2577cac115de198a560c65b15821972578caf10e112bf657e8a09158a2bec57b8aed15e61c7438f870914ea1c0450286e70daa1b1435a86a50d1e19ec578c66f0bae19c2502c7090db217a436d4a758e121bbc2f686f095fb2bf457b8afb14122b145768aef0e0a1c1c37786f114ea1a3c35286b50d8a1b5437386e90db21b4c36186b30d421a3450286630cee02143374a058cb6281432e4a7595e62bbc33d867d0ce2198c53a865c95fb2bf45048ac515f62bdc5768af315de2bac37586ed0db21b5436286b50d461a9434b868f0cf619f43378665001a191c3264af795da2bdc3484aed8d0a2b0c3434afd94122bf436b4a098d922b343654afd958a2bf43634ac58d722b1435d4afd95f62bf435b4afb95f62bdc35386a90d2e1a443428a090d0d2bf657e8afb0d552bf657e8aed0d292bf657e8af10d052bf657e8af50cd92bf657e8af90cb12bf64fd89f90c892bee5768af70d252bb65788aed0d012bc657a8af10cd52bd657c8af50cad2be64fc89f70c852bde5768af30cfd2bb65788aed0cd12bc657a8af10ca92bd64fb89f50c812bce5768aef0ccd2bb65788aed0ca52bc64fa89f30c7d2bbe5768aeb0ca12bb64f989f10c792bae4f889ef0c752ba64e485b9138d2b7656e88c295cf2b744604ae595ba22fa571cadd11792b8656e88ba95bf22e456ec5af116d2b6e004861500152b66004861300152b5e004861100152b56002860f000d2b4e002860d000d2b46002860b000d2b3e00485f500152b3600285e7000d2b2e00085e300052b2600085e100052b1e00085df00052b1600085dd00052b0e00085d900052b0600085d300052afe2dd85b10b912af62dc85af0b8d2aee2d885bb0b892ae62d785b90b852ade28d800a956b14640054ab38a2e002a558c51500152abe27b800a955b13d40054aab89e6002a554c4f100152a9e00584ed00112a9626a80069547134c0034aa189a2001a54fc4cf000d2a7625e8006953712ec0034a998972001a54bc4b7000d2a5625a8006952712cc0034a918962001a547c4a300052a361e8800295170dfc0054a8986fa002a543c37b00152a161bc800a95070ddc0054a8186d6000a53fc333000d29f6198800694f70cbc0034a79865a001a53bc315000529d6189800294e7094c0044a7184a20022537c24f001129b611d800894d708e40044a69846e0022533c23300112996118800894c70024117800a94c308740024a5f8436001252ec2190009296e10b800494b308540024a578426001252ac2110009294e101800494a308040024a4f83fe0012526c1fd0009292e0fd8004949307e40024a4783ee0012522c1f50009290e0f88004948307bc0024a3f83da001251ec1eb000928ee0f48004947300140f38006946f00140f28006946b00140f18006946700140f080069463075c0004a2f83aa0002516c1d3000128ae0e880009453047c0004a27823a0002512c11b0001288e06880089443033c0044a1f819a002250ec0bf0001286e05e8000943301440024a17809e001250ac04d0009284e0258004942301240024a0f808e0002506c0370001282e01a8000941300cc0004a0780620002502c0190001280e00b80009403005400049ff8026) (ReplayFast.packedGroup 6 0x33162d18221013e02d2661cbd70aa93306585833d011200842d04ca78b6e163c6534cbf8b4e01ac5b84a95871e1682549c5bd15262a542c34cbd898a16da65dc31b0642168465cc05b011132de2d283bb15060ee265ac5a50a1632ce1ed83b8996304440aa4caf8b4e0fdc53d83f2995b031c1cb83890b421694013805b01112ff62d3842917f932ae1c783890726168401d811899532e4c1e14ca789b213a25a0c5bd056e16aa57dc0c7165f01740444aeb861a1682582c5a9157e2e4c1f7840e95eb070c0e385be95db295c53080b6960f295452e80b69883168c62080b501462ae2581c133027e16a420e85451726103a578caf10e212bf657e8aff95fe2c0c5798b0d14122b145778b0715da2b0433a866f15ea1dcc3b28b3d010e1bba581cb0315ee2bd43b98b050e212c0e57a877516921dcc581874895e32bc453a8b3d0e252bc65788ac10cea2bb45838aef158a28245868a750de92b065608aeb165a18dc31a8b2f0c8e17343244af595ea2bec59f87230e422d0439d85f10e7932965d2880e9947328c2d58ca50b5a22540c088929947328c2de889508ae224a652c895188e224a651c8951886224a650c95315a2255264fc99f15ae268264ec9ad18e226aa64dc9b115b626ca64bc9d913b6325c64cc56d0b55325e4ed8c2f13b132564e78b8913a1324e09d814e99232f845ba4c8f971215145b74c8d918a11d44634c8b80e601dc2df4c89989e3082643c3890771321620685a899070c6c2d04c8195aa2aea63fc3e5028616a263ec9e513cd31ee0bd85aa98df01746374c79836216fa63bc3f507ee2c2c30f8b9e98eb169c0a68b25051e04dc55c4c738f3a0eac3cf4c71849a14442d94c6f80560222636c30b0b4131ae5768b0698b7168c01d8c5a98d3169c0998c3898cf231423d88c698cb236446d81ad036a16fa62bcc5718a9318e2d5813d013205f2630c5a3181e02cc0358c4a98bf15142c54c5d8bf6046262dc069181d31662a18558974b04ac5d285ac98af16d430e84a098ab12742da4c418b46016404d80b4988f311c6204c5386360ee2628c5b70b3e12b42734c4f889211442d581330b512ff61c78bfc9847308c03e808a989b169c02b8b709897026404f8ab8986303940718abc9847308c04485e518613126241848b0b81311e0c4844b0b5531161b985b6988706140c685ad1883114c2d44c3f808602ba61ec06f00aa024a61dc5990a4e15da61cc0d5164930de224846c986b072c2da4c3381de2af2618c065157130be2b382c10b7930b62858b890ab530ae0e685b4985302e42d14c278b5230841f581430b5530962668c109847022c2e7808e984305942d44c1f87be0f9460ec1790b55306e11385b709ce12a42da4c198b4a036406e85a106320ee260bc5bd0b2615142288588982b066c0e54c138b7a060c14a8b6e982314242aa4c0f815e168a606c5b50a3e2adc2504c0b96160d445cc8088981310a42ad4c07837216ca602c28307e5300e0b185a897270e745c94c018b5a167c1ec846697ff035c1c985a497fb0cf41f94bfb8b2a15525fcc4cd17ef083c2d94bf58b6611cc18d850f094e11f2569cad312c12fce569896297e32b4c4b24bef97de26a2569c95d15a6257a5f7c9a515b2269a5d0c3c717412ee65dc897497db2ee44bb4beb977225e25f4c9bd04de26fa5f3c4450892112c2d485bd052a05825f2c14d0b4d2f8e56b823497c3099c1308abc97bf11242374bdd887e16aa5edc33706822aea5ecc1690b512f5e2d38283029929be2de82e714de099c55e4bd58a1e144407985a497a716b41b7859d08cd2f4625384e6979f16cc0de8607037d2f360de85b2979708241028ab8979311142374b6796ce15545548501157d2f1e2d68593178b11442374bc38b7a291452382ea9783165c2aa4bbf875603a42d44bbd81fa095c08c4bbb8b4e04cc5924bb992e22b544b94bb78b4a0c645dac38507852ece1b9842b08cd2dce1e58b729763091c11a4a6f85ce29bc1754baf826605525d6c5a100c603640074bab855a144c2aa4ba98a5e15da5d3c4df15752e9609383dd0b492e8e2c385bc97430f1455f4b9f815e2e7601d85a097370f7c1fb4a6994d22af25ccc025063a16825c8c4bf0b7a16342608b90972f14c412f85b495372a6c55d4b9589b22aea5c9c3a9157d2e4655d84d90ac6161a5c7c4fd0a0a2afa5c6c17f03122c825c5c4af0b6d2e262a585470b520a842de4b8780ba05325c2c31f07712e0e1cc8387157d2e06031808896ff0e341c08abe96fb0ae42b785bc96f703dc07e8abc96f3132426384c3011200ac2d94b77808616d25bac2ed0b792dce1e680f9157e2b6455e4b7182a2169a5b7c2eb0b792db62d4839d07c2103a5b5c5ad0192119a5b4c4670b592d9e2ac86330aad2d960e085b296c727b44fe4a05940a24f25b0ca0512752d7e502893896bb281449b4ac9959220325adcac910152d66564880896af2b244034b55959220125a9cac910052bf657e879a95ff2bfc3c34b5195fe1e125a7caff0f052d3657f878096972bfc3bf4af595ea1d825a4caf50ebd2d1e57a875c968b2bd43ad4b4395ea1d6257dcafb0e9d2d0657d874c95ef2bdc3984b3f95ee1cba579caf30df52cf657986f8961b2c3436f4b3b961a1b72504ca090d9d2ce650486cc958b2b1435f4b37958a1af2577caef0d5d)) (q (ReplayFast.packedGroup 6 0x2b046704b4d95822d3266fcac119bd2fbe5608bee98d72b046354c9d95823272578cac115e1364e231854e9b2314ec29c4d8f8a7614d257bc5750ae52bce5798af696672bcc3954b3d967a2cca635cc6b0e4d327664e872695df2bbc3934b3395de1cb2578caef15e1325e64b89e0992b270464a4c9b993626ea59ccb391375338e6718b32941328245994d8d99c62632502c91d14092cee48e8b3a9b17246c59d4d8991de24126c3c8ed12093616477890695bb2b7446b4ceb95ba235267bccf711a933c66788cea99ff33fc6754d0199e234025d8ccff1a012cb64168844993f20b44234ac98fca2b225f9c7e517e52bf657e87cc96932bf43e54b3f967e2d2257bcaf7193d31ae635870c95df2bbc3864c9d95de3272562c9e313cd2cc63238b3095d3191c5744ce599ca2b12599cce5131d2cd66728988994332844c34ac59942262a577caef0de92bce5778af298d72bbc6354c9793ae325a64ac9c51929326e4cd8c9a9673266464d4ce39296338a504c94919c528164988a04967724bc5024b61925a2d82586c92b16c12d7e4948b5e96a7249c5af4b5d924a2d72687c92316b9343668688f699f333e44704d0d99f2237259bcb37119933e659b88c895bb22d456e4cf791662b72573c8b115cd2b864578ae695cb22b45724ae391562b8a66eccdd15c12b7e4538ae0966f2cdc56f4cdd966e22a2675c88319d534064408cea99db21fc6764cef90fa33ba682c87b19dd340e43c8d029947328c6824cfd90ea341259bcb3719f9328e59b887699e3217c6784cff90ba33c2679c85b19e533a642c8cf299eb215c67a4d0b90aa33d2684c8531a11339e6738d0a9a0f213c6854b37966e341a673c851166f2cdc4194cdb906e2cde59b882095a72cdc4124ac98ff62b225f9c7fd15912d6e3fc8b5a97e31fdc5ad4b598fea2d625dcc7f316b12d5e3f88b5696ab1fbc5ab4bed97da2d52652c7eb16a92cde59b8ca497db1fb459bcb370fa52fae3eb8b37966e1ee267dc7bd166f2cdc3d04ce18f4a2cde59b878e969b2cdc3c94b518ee22d425a7c76f169d337e66f8b4c96971dac5a64b37966e2d2a66fcb370ed92d263a58b48993f1d245a44b478e8e2d1a5a2c745168d2fbe5f78b4496871d045a24b37966e2d0a5f7c743166f2cdc3924af1966e1ca2579caf315e12cf659e8af0966f2cdc3854c9d8e1e2cde59b86f298d72cdc37b4ac1958231aa5b1c9e916c533664f58b62966318d45984ae98c6e2cc264acc9515d2336264dcc9b193a2fbc4ce8c9e99c7338c66f4ce599ca3382650cca119f5338e6718bea99cb33945f64ca199422ee2671cce312dd3396672896c994332844b54ce399c62fc2672cce517e532866508ad299c725446714ce5929e3392650c94d19412b7e4528ade99d733ac66d4ced99da339a677ccef19d1340e6818cfe9a0b34146514cfd99fa21cc6804d07909a341a564cac919b92d6e5ad8cf696b32d6467c4b5796ae34325aacb551a1d329665287e916a52d2e3b48b4a96871cfc5a14aef95de2c3259bcb3716752bbe5778a08966f2cdc59c4aef95de2b1259bcb370d5a2cd43398b3296632cc4596864a993330bc64c4c7798ee169a665c159199533560158cd499830cec6604cbb863e32ea60cc0d5183130e661c85a695af2b5c5d84bc9979216b25d9cbb30b592e6e5cd85a69b072c2c1a24b07960e168a576caed0b45360623785ac9aff05f42d54d7d82ee16aa6bdc2e70b7935e622185aa9aef11b42d64d7588d616b26b9c4690b5935c60dd85b29adf00442d04d6d881216a26b5c4410b5535a620885a89acf103c2d44d65881616a26b1c3f70b4d35861fa85a69abf13a42db4d5d89d616da561cac30645356e24f85b49ab32b5426b4d57959a0cd2584c07116112b1e56380c09aab0ba42de4d5382ea16aa6a8c2e50b79353e17785bc9a9b2b5c2774d4b829e169a594cb89165135261e085a49a8f0eec2d24d45878616926a1c3b90b4935061de85a49a7f0c442d04d3d861e168269dc0b30b4534e61f985a69a6f0efc2d24d35816a168a699c0b70b4534c60e785b49a5f2b440f94d2d8162168a695c4e70b6d34a600785a09a4f11fc2d94d2588fa16ca691c5a306de0d9a5b9c10116e5348609c83ed0b512ede2d283c3176e0c740444d1f80e2015c0474d1d893616d268dc063004602225becc2f16fa16aa68cc5950aed345e28384ff157d3456037807d1571344e2d2841517260f02688cad904792b065608674994b32944084d0f994a204a686cca51029342e43088649a1321844334d0790c2218a682c8851111340e442888a9a0322144434ca39946226267fcca3113533f66518896994332844ab4cfb92f625f267ccca5102d33de652881899eb21844344cf390c221aa678c86110d933be442888c99db22144474ceb910a2242674cca31139339e651889e99cb32844ac4ce39942256a670c97b12fd337e4bd8980993f327c4d14c9d993a26ba64dcc9b13693376652881a99b7328c4504c97992e277257fcaff0f3133664e589cc992b32544e94afd95fa1eca5c2c5a5084e2e125bbc52b16ed291e5298a47011d335e07d803918b93356011802f176a1682669c4c7083e1562668cb01008600ec2da85a108e6126a667c5290a4a2ddc08c4ccd86020bfc2e04ccb8b5601f40ae8cc9989605e2663c2830aa9) (ReplayFast.packedGroup 6 0x16fa6cbc2451b2d2d766878b5d16623382500ca01145e16fa510ca211579348609f8d210b552d2657f8b490f6e1ed457e879d0bee1e7a579ce8f15e61cf439d8af9167d2cc648f8b3112413a4e4b38969099216da748c9b9172e26da57fcaff1b6f1e2c5ff878c9d1f19c474785b31b6e1694190866e9d1f19c4017866e95fb1ebc57e4b3f96662cfa71bc79f075e1e726e4cdc91c6e16ca746c1db04fd2dce6e38b730b5538f671e855a985701dc0398d15148630aa6f3c5a51726379a740c1371d0132866728c9b132a265c4c98def19413a2e25685b6982b16d411381dd182a16d2744c8c5034a231a743c1a301c22f8a664ccc90b553a162038e839bf62c7260ac03d1829281e6078a071a6937760ed8ddc9d0301bc6104e699cd2350a73fc0890126292450b8ab8992332442de4e7d80d22f9273dcb131a8939e650a8c209cef29446b84e758b4239ce0cd8d289b47034c6d14b1597fe2c52738c495092634f26f4c5bd14fe37a2737cacf17c139b65fc80889cd7156c31785589cd30e2c2d04e6781a62c92732cd151cbd349618d8d249cc70884730c2251a29397e6ed808f09922fd261fc227187d39765808d289cb7169c25f84c117b62aec72cc3e91ac1395e06d8e5581a62f82712c5a51c4a3522729cdd5180d39461ca84791a9937962d4822d04523792727c505083a15142af4e4d91b6181446c4e4b918a069c4634e4980ae2c9450b808e9c8f1c8c1ab87209c8b1e7c6fd879c96e71f445b987ce977b04645de80f71579390e2d2838f195139064c189851c7f08b41148ab89c7b2abc55f4e3b8dde01fc3784b31921618244844ae995d20c0c5984e398b6a0cac68e4e37918a11dc4634e359ae2180c5e64e33921624240e481c50b7d38460158e109c6305ac6144ca999521692717c299184138b627d8503157d38ae3cf8b130f3938a646d81af11b134ee7078c4b1a75389e68d85b29c4b18846a24ca9882a32a2711cd03128a2b8c5a988cf122a238c47c4b0986922c22710cae9060a2cc270fcc4b1c3534de2d28d370c4e350a70ecc0f0be202ea6eecddd04fd386e61485db1a6938662d28d451a86140c5c94e179a8a18ac6a04e15807202746144e1386362e642d98e11841a0222707c21f04462ae2706ccd50111382e5c885b69c130e441c18abe9c0f06946944a0380f2280c55c8a3f179d37560148dd4952b16945cc8023152a350a702ca9f09b6242c4c18d8c9c0734540474e018dde0d243784dff9482312a6fec5a91a2a308414f8ab89a3b16d42538d1c989b04dc6264b038aca158458185aa9bf72c4c56d8bbe9bf32fe4260808f15762b5468a4df7872e16826fac4f91be715242ad4df180562f2c0444def930613844c24ded979631ba6f5c081157137a65ca8ba29bcf169420e855b1a9215245bf4a2b8ab218b42ae4a7d8a4214b455f4c81869e320455c4b298b4a10745c98dd29b2711846c98b28970316946e98d470b422e645c04b058b7a16a42a285590ab62e4427184fd0a0a2e8c2b08b0495432a8453e4d1d88e6347257ac5b51a6230d40cb8af4985730ac61a8a0d145616fa6f2cab91a2a04dc6104de3827204cc5ee4af580ee01cc57a8d14952716f42a18a930ab137860478ddb184a16ca6efc05b152a34e26eec26904c62af26edc08f0baa024a6ecc07d040a023a6ebc06301b22c926eac01f0b7d2e7e19c8b9e9ba716946a4861b1a8d37462d08023033600fc5d64dcf8b5604ec07b8c7a9b9b14742918b9294ff35b453f8d669b97041463d4dc9918a06744634dc78fa203fc3e74dc5833600fc6944a798b4e0f841c18d6294f729ec53c4c85825216b253cca791909370e2d18c4b1a69305e2248c4f0b56062458e4b1197c22c4460b4dc183322f8a6dfc3cd07962afa5ffcbff01ba169a697c1971a5d306e60d84c70b6d36f62de8c431af536ee2d981dd180d36e60c98b689b6f19bc01686709b6b207463f881e9b6726fc58889bc9b53242c4848da9090a17026d8c79f01ce1e72619c28b033e2f8a6ccc28b1b3131e60d58c789b4f03ec6d34b9589ba2e525dfcbbf186536be0838d7e9b5b14142aa4dab8e4602843904da99216123c4844a9b91b606cc46c4c15982a16d250fca1f186529f653e8a9a9b4f00e408c4aeb8b422bac30e8d3e9b4b15146424da3826a2c926d0cb411641367e11f8243157931b65808043007631b2554c55515521562636cc6d08e616d26cec52f0afd366e5298bd89b33067c6974d9783462f8a6cac90b091224226c6c8eb11d2362c6c64aef8a82156a5f7cc4b1afd363648088fd122e244c5868b53128e25146c68b35132a2ce25a0c44508a22d02578c5bd089216aa66fc0270b412d360ef85b29a1b34344884cfb91ea2442670c8f51219341e46588de966f2cdc4724adf9196239267eccfd15bd336e66d8d0697d720d46834bed97da208a652cca510452b4e3dd87d499cf1eec3ed4ca38f221e8a5a5c7910f512d0e5a18b4a9a1b343467cccf9166f2cdc66eccdd1946339c66dccdb15a62fb65f68beb19c233ea63bcc770b4533866708b4d19be2bc45f74ac195822bba59ecac116792bce5608af296672b045994d0d9582343267ccac119f12cde5608b3699bb2b0466e4ca39582328a673cac119cd336e5608cda95a72b045694bed95822fb25f5cac117d533ee5608cfa99c3))) (q (q (ReplayFast.packedGroup 6 0x3bd42d982830b6e130c76985a5084a04bc5d28b209e1716f42228c431d963acc60e4ef59dea3c2c2d1836f0b6d3c2e77a8f09058e109478585a515fa2e942d28425025e2c8257eca2708ca111457e8c4514253c2e7858ef5058e10940a3828f051a3c342328451088a2bf42de85ab183a0bc46258b2716f53c3614184251be63bd47868a2786de16da6f9c4fd1be53c3677a8f0902960a3c7858f0d0b6e376c2128a27099212fc26080891d8a28dc2db84c91ad6154468f83b302522c8251bcad5146e08846628abb18820f8c6bc4d1f9a2a35b468f8dea9ad72e9454a4ec5884a03fc2d58dbf0a0a2e9454a4a279dea3c24141814b051e3c2c78682c7084a0a342aa85591dfa36b45c48a270b5616f4178812901ee3b12513c5bd05e22e246ed842507be36fc51382211a2a35ac0b680f7192135ae1ef8d6b1af22a945848d69076604a45904a278b7a2e246ed8d35140e05cc50d8eb31af2323c6a78c41144e09b46ea8a489e1b0dcc2db4f0b858e051c2128ba51e1604a45904f0b888a2bf463d4ef5974a109477a4f09884a36e2759ca5d149e3aca783c55b07fe35226dccedf174a36e2782c3e907f13c0e0478c2117f23b0a780c425174a3bd277fc1250b493bf62a285930ab13bee0c48c430b5211642de4ef98b5616f415b82f11def373c6484ef582522da2779ce8507fe16a2778c02101113bbe0638b6a9cdf31c45c78e6f04fd3bb60c78ba515fa2c8251ac12917a616da5a7c42d0b4e0e3c69c4add90962bcc3d58aff0f861f8c5f8882b108233a46768b49165a2ec45708add11a62ccc5a28ea50f4e1efc3ef8bb9105220f46858d0515ca23444758d8515822d0c6518ce716aa209c41c8d091a062b8c46788e912062cec5a74bc988322f225a6cbf9011d2e2e5c58b4c949b2f846488a4d1aa928e651c8a3517323b9a775c59b16d137b65d2812316d129ce6bf8a73183928ee63d8a611afd39364798e4d11e12e8e6fd8e169aaf2a246ab4c618b463184707822300b2387a772ca591dca2e8c51d808897473b947734aa18b7a16a46d2854515422e8a578c2b505762bc250bc05d1bb6285c6f64a138b4631bc104802b00ba29246ed85ab198a312c6f68a1718393abe2d48d151d5e376c5098c209acf0ecc6b34ee98b46303c6148aed044a3aca773c09314923aca772c0211dc72e646a14b239af6355414e8b2295ff2bfc3e44e9595fe1f1a579caf31d293b8637786f11c762c242d44edf8192168c1b880cb0b5937e625f8df89d0b2e247424a0380da280a69dcd3b0b45392672485a6982f114460b4df780ba37da5c3cb870b4d368e6d185a6952b00ac54a4e138632384a6ebcdd70b4d333e2938cce9c37386c2d14e219c421682711cc7f18f5385e70b85a49d2f16542aa4e5b8af215ac72d85549cf323e447d8e7911e52d3e5998b45169e3a5c2d4884b1c76342c5608d0516862b945a58eb111a21f644738b5511fa209c48c8839161a34247118b349dbb35542ff8d4e9db73b6c2d64ba789b62e9a76dc3db1db310845b44c8d9c9632342da4d879b0e363276bc2c7193215ea76ac5ad088a35da769c50f085a1552767cb891d9d3b4664c85789d9f32642c08eca9d9b16b41b9842f16d13b2e2de8c4316dd3b265d485b49d8f2074690881e9d8b16f46488ba51d89387e70f85a29aa316f45b786191aa129260448a4901253a8e2d481331d453b166218b209bef169c585805b1bee34e274fce9f0b493b0e5c482a90ab139e64788e4d1a0d286650c8e789d8316042ac4ebf96c22cd44a28b5f96a62d7c598890e9d7b13f45bf4ebb94862ae275cc5f9079d3ade2cb8afd02522c826d2cda50b513ad664c8c7a9d67285455c4eb18f7e1f043da8db119453abe68a8bcb0115296e2d18c0f185208946254a6f94de296c6484ead83ba092413f4d8b9b16245c586894712262d4c4a28ce3121e343c4a18ce519363aae4c889949d5325144a18ce31d253a9e37780710de13a965a78e969d4734546104c1394ae29546094b398fa20f243e74b35928e338c59a8b389d430a2455c4e9f9a8e18946a04dc9897e130455d4e4b9c9637242d04e9d99c6339459cc995167132e60108cb89a5716dc1b78d2a9b6b207440f8db507d616aa74dc3e71ac531261d183a718922e4a74cc9c317d232526b4c5a907be35a25a8c50f17f531b601d85a1071e31b2564ca871ac533e65858bff07e22f92747c445089216a414a85bc94e32c2c5ff83f11649288e5118a70953f2a7c6ae4c238046308a650c5ad085a2da2748c5a701b239f2749ce931d2232826c6ce911d263632702ce931d223812672ce9319c936de6db8e8f19f133766db8e8f19b92d265a48ac897e72d245f94ac19d1e2b0259ece8f167931ae7478c6a993b3a3c64e4b4b9b6e2d2a579caf316a12cce7478b329a1b36dc7478d0c94133a4c5044b379b6e3a3c59b4ce39d26338a64dce911935328e6db8ca296733a4459c4b359d262cd266dcdb71d1e336a5f6ce8f1b6e2fb274bcdb70f293a566db879695ff2bfc3d84e7d9cfa169a59fc42d19692be609185a497a32f442db4b99973200b42d24afd988616f422884490b522e342d54a2f885216a42a28b6c9a4b16cc2398d2499c32e242a28b7494d3121c24085c094e329c45344a0b921612344844b2385662af254fca9f1ab535be6b78b231416) (ReplayFast.packedGroup 6 0x2d64514884319d233b45708afd1d362c2c7778ddb00de327c5d88cf71712111c62385b717a61cf4650837506da336463e89df13aa325c74c89910af232642b584391aa21c8c5608b4319462b4c5ab8a13107e342c6828ae51e16295468a8bcb18462b4404485a11c42335419c8bed07420e7c6f28abb10762c7454e8d09028e236c6818d2f15c616d448f8c451b52361a52aca5514ba34d279dc42d17823c045c74e819d0216a279cc2071c0538ce2da89211c662cd279bcf2119dd3cd65a28ea49bcb260c4c28ef505be0b645688de49e6739045688ef49c8f2cf47234f318a4a2efa797c1250b493cae5ea8f2a9c7316d42978e389e372b4c78d8b089e5b311c0c88d729e5739ac5fb8e9c9e5316ac0c38c1d1d8e027c6fe4df1998a37c271aca511c693c9e2d6842516d13c6e78d8cfc9e4b365459a4f238b5a10945904f218dde32063788081190128566148c0f0442285254ccedf018e35da673cb3d168a3a943d387bf0fb2339c3e88ca3087a2d0c3918ac095ef358c21a85789b8b2c2c5ff861f1b892cae22d8b2b15ee1172693cddb00de37c254fc473153e349c54c8aba942b376c50a8df09e3f313c63f8d629dcf081c1058c4a9de33bc4010820b1dcd307e55c85ab189636d45858cc9183e04f473f8d630042187c2d04f139e262aea640c6ef0de238047538c809e3b39045668ef49c5316ac0c38e289e3732945f54e47968a2d1c39e8e4715812d4e5a98e6a9e332d0c6514f178b4a13fc65d8d429c47388c2d54f158ac615f2789c5630af13c462d6837318013bae77585ac97bf16b42c88bde9d8b3b1475f4e298b5638a46644f0f9b522cd2714c14115712836475890111d223f448c8b3b166a3afc48488f9141a38a44714d6991d623a44808b0995be23fc73c8919140a3afa552cd0f17a937ae6858cf5109620e46398a131946339c5aa4d7995ca3c2a6dfc7d11b7e1f3a775c3731dd5347e2ca8ba89ad716b42cd8bb2946f2d545094ec591f231144714e9b87063a6a593c5910aca15e2786ca5d14c23b2a596cc9105262af256ecae3188936d62db85951b693a2604b8c289b6b36d409485ac9b6b04a42db83730c462e945b44ea9886a358a646cc8d1d5137e66fc8db51d12323456e4e79991a39e2752ce891d49361e6fc8d869b1737e46c54e059bf238126dbcdb51d1232346db4cdd9b6a3a2466e4b439d122d0a675cc8d19d534366468db51d123432683cc8d1a0d28266fc8a08966f36d47448b3695bf323456f4cdb9d1236d466d4cf7991a33da5f6ce891b6a2fb2652cdb519492fce5f98db51659327e6da8bf3193d284e6da8826988b32344674bd59bf2250a57fcaff0fc12bce57987ac943b2bfc3f14a299b6a20a2511cdb510553c2e64688d095fb32344694e6b9bf225125fbcdf9128d363657987aa990f321c2d24da19b4216b2550c5a908322a8259acdf911d623a44818917161a281459a8d8d128a39345fb4c678266392e2d3805d164936c62618ed2996732cc2d24e95988e35ca59cc133161d322614c8b1700fa3b7c6b98c471911366e6cd8b1c9823130c6084d2d80ba16ac0998b1d18423a8c6658a57013e34b275fcdf91d7d2d7667d8b5c99df2bcc7448db5191a37e43d587c30fba2ee4414883d1a162cf45a28ea50f4e1efc3ec8b55104e20e46848cef15ca23442d588711b56340c5608ae31686233c65188e915a623f4652891917d6281467e8adf11f23afe48a8ebe969316ac09e8ec78b56026460e4e359c6a16ca5f9caff17e63b1c2d58b4916721f9a763caff1b8e2fca57fcaf315fe1eac76385a91d2a36c43da4ec795e62bfc3d58e9518e61eda6dacdb51d8e169a646cc8d0b66392c63385b497e71f845f94c37986e16b2579caf31d131d9c76f87649737169c1c48b9a98cf319c74485a09c5338a46328095157137166e285a09d2f130c74b4ea98b6a247c5058ea89deb260c5d3898497b72d646e387d8970b169428683d707122e12754cdf915be251c47f8e791226243c5a98d0f1d5137e64a08b8b127d2f665278ab8962b2c545ec4ebd894e16ca74fc5a50a4214b45c98e9f1d7a35125ebc4171a6e374c5ff8395071e2e4c5eb8f0097f30a0c2bb4e678276399a784c5b70b2a35725cfc5a316162e7a77ec4191df934be10482231a5d3c062bb8ab30af13c161c783391e0928d6284850b0b6600ac2d24bf791c62d4c47f8912997b32f45fb4bbf8b3615da691cd23177d337e66f8e74977f04a42d64c03898e1552736cedf06a62e647364d239a4616742db4bd98b522f642ff8c02986316a458e8c31177e3522691cd23084a2e9451a4d238506348c2128f010ab22e2478485a9058e051c147814b0b462fe46108129174a2c846fc82211a2937e66078d35020e3acc63d84491aa12fe62128eec9e0310946dc4d239a4610940a58db9169a3c02691c4251dda3c241638147051e052c69184c70b6d348e2d48d231a2a2fe421285b71bf22f6a691c4251b712f6e56a85ab183a029404f85b70b4612fc5ed8d229bf3130c6fc8b790b660fa42d28d1b0b420e3c19c83f8969b0d545a64f09858e0a0c212814702920a3c0a5828d1e123bd42d98e6b171215142de82f115fa11146218ecb1e1616ac63d8c1d19c232445118a29020628741368bd5099632f40474bd5884a15547698bd50b4a04c400e85be95fb)) (q (ReplayFast.packedGroup 6 0x2cdc73b4f25975216d45858eef098616cc6ec804318c1327e5d28c9e99032e242de8b0b0266061c2038ddb14e229840378d4517962e640444ea78dde1bc47008ea719020d3c7998abb1a5e16d448f8f249893312462b4c9f8b7a0bdc66c8c7d05e2277c17989d5192e09f474c899105ea228c52b8b511e5e10b45858eef16422da45e98c4715020dd42aa8db1175628ac55485050b662e246e38a61193e39ec50b8c389cf714146e38c9f10622fcc57f88f30b6636ac599873d168a3a945798c47085a3bbc3848b0b0f6a1f0c3ee8b5b1446210473d8c73080a1134222840307fe1e9c42488710de21efc6748bb115822f6c3ec8ced19ee2d0c5148ae1194620f457e8ad31a1636245ab8d0514262b9441c8f0b1a1223ac681890115c6311447488fd12322d845028cf91d762cdc2da891f1a3e15e43f38f01193236dc55f8bad1c420e141848d44966f386c04c8a509d7733547808b8e94a316cc5e581dd012235c46dd8a511d7533e643887b50a0a23cc2168eef161633e459b8bbe99f33bbc67c4c1f8f6a23cc77785771a8a2cdc5cc8e769cf72c2c2d48133167229c473d4c9f8b66311c2168eef1616327c6938c6f0b52081410484451da2307a64fc3f10b66311c2168eef1616327c0a38e7b088a0ffc6a28b990112292451e8cc91e1f32642bc4e7b97123a047518bcb052202247798b991a89327e57f8dab16661cf45a28ea515e61ed43e187dd16b6288c64f8b0b085a3bbc1f88577171223cc2d98c470e1239ec6398405089a111420183ff0f4e212443886f11a8a1efc5d88ac117322f6c3ec8cf7168639dc5148ca30b6a247c4218ad31a3e15e46748b570fce32646768a13194a2b8441f883b15fa342c6848d891a0a340c5728ae31e1631145d6833906860c5c77a8f0e975b168406c803b18b638ac6148bad18ba3b1c51f80f5025a39045064e7b8b5204cc58e8e811d462f2c69780890b6a2e6428f8e7a99f32c2c73b8b9919f23512673c871167216a463987b50a1e23cc27e8c7116162cdc73b8b9919f2351259bcdab16661cf45a28ea50f4e1efc6e387d91672212457987c5143a1f7c5ad8a2317b628a44218ce919da2b8457e8831107a342c6828ae51e1623ac4808bf3176233dc6c285a90e1216d448f852f0a3e2cec3f38abf16aa284c41c8d091a062b8c62288e911fa24645b08cdb1c4236dc37786f11c022cda66dc0d91c56352a73bc5b303ba34bc70f82051cee0242715c03b185205bc62e4d338a4a373473a85b496bb148c6a64eb7997a10b40998a71181632d273acd491ba6351c5ff85a1173200f473a4b519e5e16f417b8b0b16a20bc45d285a7098616cc65e842d1dde3c0475b8b8f1c8f0e0c6dfcd631b7e022275bc5a7152a02225a8cf2f0b7a0bdc52b82f305e20bd45d285a714562e242168b510b662fec2de8b0b1d6e3bbc5908bd31c8e29842bc8f0119322e3c53c83830b52358c5ae8dbf950e3352723c43b0af12d760448205041238a26c9cd9308b5295e2de8f2f19b231f413e82f305e20bd44ea89df0b6e264464b8e9914ae2d745d28e46986b077461a4b61961a2d845988912969b37242b585789c8f130c47985b3197a16ac2d6842d114621bc3848b0b19422f4c7778b2109c61cf46378445130a1ed42d4884b1c7637647238c0b169a346c75285a115e61f0c50e8cb709fa14146df8bbf0af23c043ee8d330ad610e45c78e2b16b61f9c6e487231c42336c6738a2317720ce467e8b55193e28a44188a131762210c41e883919ee33a46858d0919da34146818ae115ca2b8c57e8f0b188a36246b44cb79dde2e0465b8d43072a3c0471e4b5d898623cc2d98a910b5616b421688a316162d746948af7076a396a694cb0b0b4e130c2d98cbd0b5a10b454c85790ad6372419c85a10046022272dc5a716360f543f385ab085a3a6c417886f0e122c2c2228af70b522ffc1db83b10c3e0e4471d87b50f3e16842bc803b00463c0472d8437087239d46948abf0e7a1f44391891f03422ab478e88db1bf12d762d385ad085a3a6c26185b3197a3bbc7808b8f152a022252bcba514ad2cde1a680711b523ccc59a4db797ee36dc59b88fb122a2d7c5ae8e6b17aa3a7252bc5ab0b7a0bd42d68f2f05e610b42db8b0b17a63bbc5908c47088a16a452b8db1145616cc5c48a611a4d2bb65838aed1aa1295e2de82f50b5a0bc42db8bbf161616ac2de827d05e20bd42d68f2f05e610b477785b717a62c8422285a914ae13f4282850f0b661ed46d685a71bb2376c451884b10de20c45f98bb119ee23cc3848e3b1c8e3a9457987c3143a36fc3ee8b5b144621046748ced15c22bf46c4806f188e1cf466c8c7d13be275464b8e99132234cc3f38bb9145220f46858d0515ca3c2c4758901145615e47808b8908722e3c7158a610e46339c5e58b551a36284c71088391b6e33746848d0315c631144748b3711fa39e448c891516be2d745028b611e5539ce0118e729a6701bc5cb852f0b6a383c0ee80431a6630d4698819714be345252bc5bd05ea16b479782f3085a1552530ca551aa2298452b8d349b5b3cbc2de82f50b5a0bcc2168dad0b560bc45e084fd1b7e28ac2db8b5111e616cc79d8aa71c5616f413e82f5114621bc2d685ab05e23cbc179842d1642111442587090b5238ec7238ea515e61f0c50e87dd16b6288c3d387bf0fb2) (ReplayFast.packedGroup 6 0x2f12548c5ad08262f1253dccef166a36547704c37841a346a5e3cee7185136a678385a89c6b16cc6ec85a91d3e38d47834a159602285264fc36f064e0da2797c91916c1355e6ab8b8e9c4f32f42618e26961317f4584858d1e5e327c5d28bb30b6d2c2658485b6970f03545c34b098b7a327c17b8f2f174a2eca678caff17e2288c4208bf319d233c467b8d8d16662d1475287a70f8a1f745dc8a29107a342c6828ae51e1623ac6c287bf0fb22d5450988391a12340c5718c4511d22cd44818b0919fa2fac6528ad319462d0c56086ef0de20d2c1a68da89a5b147c2958abe9d473a8c51d810b1a593ce66ba86291aed28ce5198f389c1716b41ea8b20971b28fc5f14c9f8252327c2c68f2f0b5a10b45c68363174a2da25c6cf2f0b5a10b464f858d171a169c7058b0b178e3b7c2db8c370b5215142288a7b1ae60f6c1e98a9105560bcc5b88b911a42359c2af4a9188a215142db842d0b1a3bf46f98a911b922e446c18b951e2a158c65382dd068e317c5478d91156214da61bcf2f193e163470585ad085a2f1c73c87e70b6e3b7c61b873d114631045c685a71062277c3848b0b167204cc1558b2514e236c45338c691b46375c3da85a11e5a270c7588451174a35ca758cdb310e236ac5998b451d4a38ec5608b4316963ac457987c50fbe2f6c514883d1bd634145728f0b1b8e1f645aa8a1310722fcc50e8b5b1446210c6808cf711e633cc6768ae115fa362415589d50b6e37bc4c880c3018a163466c884b1a12340c5718c451c66325464b8ac505b63ca2719c8eb120233bc3cf879d1c8a03b40758e511c653ca62d982e105ae3ca452b8c21163a08245218a6d010e2f3a796c5ad085a142c1ed8cb50ab635246b98f2d060e2d747794e7987aa3bba56fcac11686328c5698ca5123e16b421688a317d633f456f88ff1cf224645b0891516be2fdc6468e6b15de338c7498e2117aa36dc6878e4d1a192bbe55f8b8f15dd379e77d84511bce01f47814e4f9722393a5e3cba5178d379e63d8de719912f1e79785ad085a327c2c68c41171a169c7058bc7164216a46278b391c9616b42168bc70b522c8477d8b0b189e3c0c03e8bdf0af2326463d8cc91482042c6074b8d990a06547058f2f0852327c2c685ad171a16a42a2845116da29ec2db84290af23c042b18b8f1b92157a5c6c5ad1e5e10a464f858d1b722e32604c09d01f635fa5c6c5b7174a382c2d68f2f0852327c2c68c4116162e345e38b2118120a941578089173229dc6f485b31c222a5401185050b420e3c6a28f1f163a3c045894de98a1e130c2af4a778b0215e2604cb0b1b6216cc6048a2b152232f425f8f1314ee0222604c5810af1382e17d8e0a98b32a546ed808904123452705c2f9193e16346208f2f059a382c62c8a2f9672169a62ccf2f193e16b42c68c5906c62e9476c4e0b8b5a10b42d484510a8a29ec77e82f11c15316679785ad085a327c2c68c590b5211442a28bc71dfa28bc6048a91171e0ecc2db82f10ac237a262cc5ad1e5e10b464f858d1b7216b41678f2f085a327c2c68c411616331469a8c0f0132028458085b71b6216cc6938bcb01122e6401185a106720d0c1c78c59172a158c6ac857f156a30fc2da84810922124c7388d5f06ea0db473083d31ab633345c78d409cc316b45908d4508aa356a550c0db175d2b562d380db051a2f925eec5a71d220b2c62d4c599576372462c4ebd8b6e32f41068ebd1ab931062d58c9f0aca310417d8578988316ac64f8f2f0b5a10b45d28bde9a7b168424b8499094a333469e4a939b6216cc2d3842d153237645498e5f15a234541108c40952710b454c85a71cbe2a4c5ee8abb1a422b54587828f1a292f762168a990b562a4c5ee8abb15420d6c56a8d351cc2397a6cbc0df1b2d29de19c80230b41356e2da8d5b1a7a29dc5344e679cce169a6fec5a70b5204cc0c38b3918422c74740828919960afc6fe4e3598e22e6471a8090993f16f464f82f50b59327e64f85b694af2dec52b8abc9ca314142958e509e6f1c245198dd91e3a212479b4c078b66008c06c803b19ae317474480f50b6609e413d812d1ae2301c63c81a316f53a260618e8894af0af463d4c9f993e16f44c882f105ea0bcc17b8a5716a23cbc5d284c311e616cc65e8cd918fa277c4ea8c97114610b42de8b0b1dde2c845b48bd316f2311c54084e306ea26145df85791e02326421d8f2510623adc3f38dc719ce32042828b8f172633540444c8190e21ed46d58b330e7a2d147528af30f8628745f88a2310821f745dc8a29107a33cc6768ae115fa31cc3d387bf0fb22d54509883919ea34145728f0b11d624045f98d0119ee36242de87091616156c699840319023a64378884919dd339e2d4813316723ca47258c7b1bcf29040858c0e9d6f15e421d8c991e022efc623842d1dde2c2c61d8ba90a5a3a642da8e1b013e026475b844d1d3e2e4c6f38ce7173231c45284eb78b5204cc725810d18f53c96585842d1dde2de465e83f11e4a3adc7838505181632a275bc43b19322e5c6238b0b085a3bbc5bc84c30b6632f42d481331d6e02247818c1d18f6346c0148a951d76027405080f501fe16842828551171e2c64645839f15122cac22d8acb1546117c2e08d8f15860c942994f2587e22c2c7778b79098616cc5d4852d0b6a386c04f8f250b522e4c6898ebb18e2)))) (q (q (q (ReplayFast.packedGroup 6 0x20e46848d0315c631146c687c3143a1f745ad8a23108233a46768ae115fa2ee4514883d1a1634145728f0b11d624045f98bb119ee362453d4dfd9bfa16aa544ca89024a1692544ca8905e216f47998d67194616a45d28bc499472a242d38ca305f210b478d8d6705e216f459c85ab08922a642db8f331aee289c5ee85a100ba30fc2da82cd059e15945878d351bc60d645494b398b4e3c6c02e8a8915aa0be465185b71ace36c42d982f10b7a3ccc59c82c305960a3c6e18f3908a2305a582c5bd0b5211442168b05172235ca60bc133188e11246648c7b182e366c5358b7a95132a2409285a495132a242d38f1b00ba328c6b38d010b52105c2288a991dfa0bcc2db85790b4e16a422884171ace0aac157854516e2023c6d28b030692393a77ecd67194616a42288f33082e2f1477e85450ab60ecc53f8d6d152e16dc789c4c11e25305e6238c1719963082680ca891ace34042d585650af134062db8ca3151210b45d28f1b0b4e2ce40998c6700ba3ccc6518d6717be2c845e98eef1da2379a5c8c545085a3bf42ad8b91076629fa544cba5151204942d24a899e66328c6b3842d15122fa40928d0097d311145904d018b7a0bcc6b38ca3085a2a246f98c730b6e169c78d805d1a023b7c6d885b31e662f4c5f489c319b231f44ef89d5192e32542d58bab09922c845df8f01188e2fc45bf8d1f1d3e3c1c2da8b9918e238d46dd81971c3d2eae43885ab0b7a0bcc6b38ca3085a2a246f98c730b6e169c78d805d1a023b7c1b683751b6216cc7998bd317d2270c66c8c7d13be275464b8c951322228c2aa8559175614145c48b210af23c0462383ff089a32645c78bf114c23aec5a483811a3e307c52885b4951316f42db85a71e3601746808edf19460bcc6b38db10b663ccc2168bd30b522c846238a8916f231bc6938ec314c12a262de8ca305e610b42db8d671b62169c78d805d1a023b7c54485ab0af23ccc590843508723c042d485b31bb601fc5848a830992389c73680890b4232dc5a68d571d752a262d48f330b6e2f4c6b3818718d22c8421d857895073ccc65185bd0b6e0bcc2168bd31e3616a42d3805d1a023b7c6b38db10b66376c0378dd9161215542ac8b890aee2c847808b97188e2e3c5308bcb0112346c5cc8cd500522a0c5448aeb1a7e09ec09085b516022bd2680cd671e6632825f8cf33114621c44188bf30fce16ac6e38aff17e2288c4208d0119ee23cc39e8dab16662d147528af30f4e1f143ee8bb9145220f46798ced15c22bf46c48f1b18d216cc4c885b705e618642d3805d0e12359c3da87bf0fb22d54509883919ea34145728f0b11d6240459d8f2f0ab6156463884c90982301c5c38f2117fe036c06981451812295c54d88e711fa246463c88491a122d846818e0115c63bd47624c7988020a746a28b990112023406280c302be31e46884f2190e220c45f987e70b56371c57f8bf1144621046808cf71b562ccc5a28ea515e61e9c3e287dd177228a441e8cf319da2b8457e8d890f7e1f645aa8a13107233d46828ae51e1623ac4808b3b0b4e319c4248d091a062b8c62288e911fa24645b08e011e422aec77a8a4114860a4475f8c3511f236544718b351536247c021825d17792d864388aff17e2288c42085ab1b562ccc5a28ea515e61e9c3e287dd177228a441e8cf319da2b8457e87bf0fb22d54509883919ea34145728f0b11d624046848d0315c6311447488fd12322d845f98d0119ee362459d8cef1b6e2ba477a4c6798ce169a797c8f31e66228c43888310fce16ac6e38aff17e2288c420873d1b562ccc5a28ea515e61e9c3e287dd177228a441e8cf319da2b8457e87bf0fb22d54509883919ea34145728f0b11d624045f98d0119ee36242d989910b6e169c78d805d0e12101420188490de234246778d031306261457182d5045231145a48bcb11d2301c47e8f2f168531a62d585b30b4e01742d48b3918d204cc6d18e4b17fe036c52b8a6304820a7458e8ea3143e29b451e8a431a8a2e645e64c79824231e2751c5ab02663a8a60ccbff01b230642d0850306322e8a61ac5b50086097461a4f1b974a328c78d83730b6d3c6e6b38ca3085e2da4799c195194704a42d64f1d8a0637ea5abcb5714252f6e76f80c71ae531262da8c491ba52e1e438883117e6169c2d58b3910922ec45c387b51b1a1f0c50e8dc70fba2d6c511884119d233b467582f511462b8457e8dab16661cf45a28ea50f4e1efc5ed8a29107a342c6828ae51e1623ac6c287d90fce2d5450988391a12340c5718c4511d2240c59d899100ba16cc4798ea711fa33bc48c8b611dea3c746db8209180e2ba2627c5a7189e2c3a5c3cb870b4d2d0e56088fd167636dc5a18ae919463ccc78d4da59a42313c6d24bf78b4e03640348be495eb383c57a4cdb80d2336a586cb0d17ed38de5708afc95d32ba42d04b4b95fe2fc4511884119d233b45708afd16662d147528af30f861f745dc8a29107a342c6828ae51e1623ac4808ac116862d2c3df87d916aa284c41c8d091a062b8c62288e911fa24645b08bf3176233ac6c48b3b1c4238dc6db4c6b98d629d464e4e2f80fa38ba66fc5a1007a337a6e1cedf06de37646e14b3b967628145988916987b00ac02d8c3d1be12aee7008abb0dde0d3c3784d6785ee16342de4bc5978a16b2600c5ad06e6108c6004bc5882e) (ReplayFast.packedGroup 6 0x2b9c0218c611e6e1f9c5bf8e3495cf0dcc38485b5123e2b9a753c5a51b6216cc64d84170b4e30241b9805d1dbe16f44ea89df15122d8c63e8c971d3204a45e985fb0b56334c42487b50ab215545c48c711d4e036c59d8e0b022a3bb45d483ff15da16d475d8b371b812cee2d380db18e221c44188c731b1a16ac6e387dd143a21046748ced0252228c71b8bf3176233ac6d58b3317a61cf479a87a70f7e1f645ac883d1a1634146bc88eb1b0a23cc4808b3b0b66017476f85bd025a04843f38cd7146e20e46848d0315ba23a447e89191d0e062c7028e3118ca010c47185b5123e23e458689151b162d4c5058b8f1c4231ac78c8ad3194a2fac67e8d0719f62a946728eab14113a1e3f385a701b62e2447985b31dbe0174384812917a61cf445185fb024216ac6e38c7314c23a1c62e8043020e16d448f8c631af626442d3805d14c21cf44188b4516c226126bdc8f30b6616f4544827f1af62e2c78489911c7e2b447904c5d99ae16cc2d3805d15123a246148c5d013205c40b78bcb191e33846a58a3104e629947294e878b4e036c02e8a8900763a1c0118c2918ba0a4404c817115722f2c6478c79949e0242753c5a51936105c2ac8b890aaa37cc6d88c091dbe169c1b985bd13aa277c5448b6318fa325c74c812917a6334c42487b51d4e382c63888f30b66169c02e87090b7a04a445185fb025a04842d58a8918f2062c6ca80d3022237746078c290132027c04e8bcb1baa310c2df4d958b4e16ac02e8e050b7a062c30088f30252228c438883118e636346e387dd1b562ccc39e8f350f4e1efc3ec8b59107a342c6828d790fce28dc41c8d091a062b7447488fd143a21046748ced1c6e23ac48085b317e62ec46758d850bf604b40908a8919ae319447188f91c62010c2da891f1b1636545058b8f1cde2e2c1398f091a9e26441148ee09c0b036401d8e319c62317263cc7e718e2169c02e85bd0e7a16ac6e38dab10e22a244188a611dee32642be8c791c0a010c0ee8b5b1caa09fa702cc7316663cd43d387bf0fb228dc41c8d091a062b746c687dd143a21046748ced1c6e2fcc5d88ceb16b220f46858d051af223ac6c285b5123e147c6968e6f17163c244c88e051dc33b845a54c798b4e2a2406c803b16b53a9e6238ea6981316940948ca09887280c0484f218b4e017443888310b56371c6d58b331e6a1e9c3df87d90fce28dc41c8d091a062b746c687dd143a21046748ced1c6e2fcc5d88ceb16b220f46858d051af223ac6c28f2099e3105c5904ae79b1a1f7450e884119d233b4599836f0e7a3cd43d387bf0fb22d6441e8d0b1a0a2b9c1ba844d19e22ea43f34b6190e220c46c687dd143a21046748ced0b5636ac599873d1e6a1e9c3df87d916b220f46858d0515ce2fcc5d88ceb1af223ac6c28a37107234246818add1c0a16f42d3805d14c22d14770898316c20b8c1168ad116922ae2753c5790ab232645c48ef69e433c847538b609927169c0698c9299a7334c2d28c9b082e2e940948be899a7169464d84170b4e16ac0998ba502522f4c669805d18ce28bc6d18bff01b604446d885b3188632f46048bdb1bb237fe6148dff181d30262d28417188e11447838c090b7a31c45f08c7914ad310e20b8559080a2c82669c41706e635cc2028cd299372e9464d4b278b5616f40c38ef69937169c02e8c9a982f2dec62e4e739ce616825ddcedf018e328264dc5a919362eec6d185a51512305c5938579025216f464c82951922310c2168b209c97169c7258be5026e3a825ddc5a701b60a1c5f24c17982e16a42d38c9b0b5604cc5dd8b7101b60a240948a23162e37f462585bd1da215e46ba8c9906de354c0858c28944716942158eea982f16942168eee9da316a47688c169bfb16a414a8dfc95fb312c2d485ab026604146bf4e838b520a8c7288e829937326c2d2842d0b5236c42d98afd008604a45e98ecd1c36303c52c82231a2a376a57ec5a51b6216cc2d38c9b085a16a45448afd1b46376c51180db16e62c9c2de857902522f8464c8bd316423b746238111160e32446078d1502b6290465f4b73825216946d888f3109620c45f985a70b5210b464d85b515fa368c2d98ddb1446036c06c85a11ca22dcc3da8e451b1a1f7457f884119d233fc4388ced19d61c2471d8b3d0b5636ac5608b470f4e1efc3ec8b59107a342c6828ae71b1228bc0998db313aa270c4ef8a8916c6228c5e98d790e7a23ac78c890115a62cec5ab88391a12340c56e88e918d216f45628c97192a3c3c70587e713222b7a787c5ab1e1e379a634c5ab0b52061c6344a239512169c7258c6717ca056c0ab85ab164e15e40948c9917a6324453082911a292bf62d2812917652d6e62e8c2901ee05c46484c9b8b4a10b47774d3d9a7a34b2504ca0919352bfe57f8b5a943b28745ad4d8d9b1a1f0a573cae715f92d6e5ad8a2296b32d645144b47968e3a9269ec4ab1a7938ae71585a299b7336c2d34a5794ae16aa596c2f316592c8e59185bc969b18c45a64a4d949a16f2501c9ff14052fa65f485ac97932f242d64c379dbe30da744ce890b453a6e74d85a69db33b642d64b9f866e2e7a59fcb3f0b49365e12c8d96981330242d54edd9dba16f2508ca11147134be02f8d2e989b31342d34c3f987e168a544c27d15112d1643885ab1b562ccc5a28ea50f4e1efc3ec8b551426)) (q (ReplayFast.packedGroup 6 0x18b402e8cc3188e04a46d1844908a216ac2d48c671bb22bf26d1cc470b4e0a3c146805d1512368c2d48b41088a16ac6e78b4917a633145174da38b7a169c147828d1b46376c5f08b231a2a2f4c52a4a2f949a2ae2661c129024a1694604862d16413b7e02e8e631bb530265d28c091dbe3bba604c129174a16b476f85a7024a2ed45448c09198628bc2d48cc71b02382c5a0825b05a5382e70585a49b031324141855b1b020ffc5c04cc78b4e2ed42d681250b4a2a246638e0b1682096c1694cc3981216b476f85a700ba04942d28bb5151208841128cc30992130c2d98b710b522f2477b8e7f188e313c5a08b491572294c0488b99004639a2529ca4f14a63b2a73fcc09024a169476f8e0a9def169c5da8cc309922dc42d48edf0b4e2ed4141855b0a8a2e24162828d179216b45448ef7188e2c825b8c05d1cc6023a661cbb5044a088476f85a700ba04946614c09981216b476f85a7024a2ed4544825b145e16a45b88e7f17d20b4c5a08bd318b639442d04be99cfe2dc451785a9176a30242d68edf0b4e0494141828d0ab62e242a28be91df2311c5e98d7318b60db41ba84e51ba6168273fcb71024a28bc2d48bb5181216b476f85a700ba2a2411082251cfe16ac7718c9319b616847288c47189e2d045a48ab915aa2932728c5ad1ae60db41ba84e51ba716946e9839d075216d47288d2d1891336e5e98cda9dc70b445da4e7f945e16a476f8be896e328bc2d48bb504b63b7c2d38a89198e2dc46d082d296e33b7c2d38bb500ba049411082251987169c6638cc316e239fc5ff8ee2945f2ed476f85a700ba04945448da315aa28bc2648089011e2e6403e8d4317fe2c946338c7502b6055c2d58bdf14dd28be5da85a700ba2b546d18c090b6a3b7c09285a51512331c6618a2f17ee31345878bff0b5616846a18e5f17ea2e640ad8157165e2f2c5ef8a6e98132e9476f8bb50b4e01745e98c3e9dbf04942d2842d025216b260cce650b512ed60928bb49e6310645f44bb5976a1694798842d18323b7c6048b6b1daa0f6c64d4c09818e306660c85a51e6210b45da85a7025230241ed8be917662f4c2d4805d0aee14942da80431c36303c52c82231a2a3782798c1290b5930662d385a51832321464d83db1e6204a402e8be517fe3a442d08bf91dbe32825fcc5a700ba16947098b3e9e6315e460c85a9176a15942de82951932169c2d28c8519360f6c79885b517f204a45d9805d1b46148c28e804305120a1c544853d04ea2eec6488edd162e311c6ba8e1b181e29547598e0f1c96284409b8b1497f32fe42d34c19974a16945da8c85082e11140948b209aeb0dbc6ba4bb5824a2ed2533c25d0332036c1228be29c1b00ec6cb8c16976b169c02e85ab0b4e2ed42d48133174a16947068b2516e22ffc5338c190a16300c642842d196a30b46a485550ab62e642648e6d011a2bec0448e9517a6283c6188b1d1d0a041406c811302223a8c5398a250a46353451d85a1148211e46154c038862300a60cc5a5183210b46424c19990a169c2d58bb50b5204cc5b88289164a299c5d285a51c1a041406c85a1183237f42de8f1d1c263b7c0638e9519122fba78ecbff0b5616a40998ba51e3a3bb45104c198b5616a409985a506e630645108e9582fe3a5278ec5a51a863c7470b4bb58b4e01745d285a51c1a2ed4285841d186e34cc60885b2986f2efc6424bb5974a169470685a70b562ed46428417186e14946e6851d0b6a010c70c8db91732169470980891ba213242d98cd118a138662d28e191a8e2ffc2868e2d0b660e147394c37977e32125dacba50b4a106c0948eea9d833b045904a218b52288458e4e0d824a38346424a218b560a6414b8c4b14e628846bf4d1797a216ca692c5b5043e02ea668c36f1dbe169420b820d1dce16cc70d8c290b6a00ec25385a119a23494709851f0a56345c5c98bb49c1b302470685ab174a30dc64d8c9708a2169420b81291ae5325e26185b3098e154c26484c1186e2e942d385bd00ba325c73e8e670b4a326c20b8e4917b63bec7568b9704aa2cb4617857c9d5b16f412485a51512169c13f8ead171616d46af8dbd1d220ac42d082931ca22af456d8b289b7b16f414482a31b7a38fc5668ba69c93169c2de805d192e39f47338a89011e02240948b991ae6350c77d8bff17ca392414482a31b7a29bc5ec4c3799362e942d384c30b66131c61b85a100ba39b42a98bd70b4938365d285a51936105c7068b6308a204a46b94e0d96c630242d385ab00ba399c5d285a706e6017473e8c9b0a8a169420b8a890abe37a470685b30ac215f45888b970a3e3a625b1cba516c53a6675685b4992f399c5f08e7d8b4e036c1438be496c730242d28c9b082e169c2d58a8916c60dcc02e8f010af204a464c8b211df638342af8b8907fe3bdc6e980db050e39f42d04e0d9dbe105c2878505171e16cc5c9820d1c192d8e2d28129194130266048ba516c531f66ea809096c7326c2d2841702522fa2604cba50b4a326c0948bc518123b7c2d3837300ba16f44ea89df15122d8c63e8c971d3221c4669884910621ed42d28c9b18e636342d58dc70fba28744208ce919da04a44518e3717e62ec46758dab1666105c5e9873d1e6a1e9c3df87d916b220f46858d051af223ac6c28db11be616cc47989011d4e130426484e319e226144c88f010aee) (ReplayFast.packedGroup 6 0x4a42fd85a51e463b4c2bb857f1d863b7c11285b705923b0476782210b522c146278b7514623cc45a48e570b562f2c55c8da7149608ac6ea8d7094cf2be40928a670b6e305465e8597176610945d281291e0a2f4c559851f0af230fc2da4c1595f2049453385a50b2e3a6c60a4f05976610945d28f050b493a6e5d984251d3616ac1c18d6318fe165c5d28e47041208146258daf0b6d299e57c8125190a04a45338acf197a2ff42db85a5172e165c5d98425174a04b40908bd31e46316c6078a070b42010c5bb81110b6a35041698af11b4216a47328ddb02aa31646cc8c8b026a31c46ee4d418a3e16941c784250b2e2e9465e8579193235042d48df317262edc6964d418a3e16941c784250b2e3bb46a08dcb171e2c6a567caf9024a2ff453381290b4a32145d98425178231c42cb8aa90b6e2e5c5d2812d02422f4c7918c5b181e281c2d08043022216d46968acf186615e46488cce986716dc1698af11b4216a47328ddb186637746454a678b6e299c0948af9024a32146974d418aa22e2425f8cbd0b2e10940448b991a822ed41fc8339169a3c4c2d58aa1164d34be65e8bfd0b4a2e5c2cb8bb3084a2e947918d2f0b6a14ac28f8d651dbe089411082c90b5237cc5c98bc516922afc66a8ab91b53294c0484d65976610945d28bd3024204b42cb8eed197a15e464c8dd1163631c45c78dcb0b522c145c98f3107c2359466a85ab0122385403a807b1d1b16fc1368e8c9b970e0c5d28cbd0112346c66a85a1150e0fe419c8b4d0b5604cc6e58bae9ba32ecc5d28425197a154454a8b2e9a5f165c5d98f230b4a1094697821f1ba23024701838f1b51299e2db81250b4a2ecc21285971552321457c8b9717fa04a45e08a670b6a34b45678c790b2e2ecc5d28f23192215e476f8221059216a45a48bca9923165c5d98ba51e4610945e98eed041215645c48c991d8232445308d97179616845a48c1894cf299c0ee82271e0215e45d28e6f1d8216f263ccbb3084a2f042cb8aa902522be40928bfd0b4a2e5c6428c090b6a34b42cb8bb3084a15645d28eed1e46333c2bc8edf044a088416485a9169231e46474ccf8b2e2ecc5d28f23084a2f4c7768acf0ab22e245e08c7119323b047678c9114c2036c6cb8be30b42067c73285a9169231e61ce8ab919aa31e2604c5971a5e299c0ee8227043e3c047018e6f16092ff62d28597176610945fe850b18112be62d985b70b2e36c409285a49d8715dc2bf825b16fb2df41694c85990a2ecc7618af90b6e04946678ed7195216942bf8b9f174a10940948eed17a631da5cfc4251d362e7c2b4856b171e37242aa4ccf824a16942db8bb3084a3b0c57c8ccf0b6632bc6da84c71a7235845428c14995f3b0c57c8ccf0b6616dc0928caf0b5616945d984251b7e28f42648205182a312c1c18d6318fe36be5d281291dda2f4c6d74dbf824a16946df85b50a3e3b0c57c8ccf0b662ecc2128ba51e0b391c5c78a95011136fe7618af9199e16cc2db8125195e16ac5d98425008636fc51e8205189630a45d2812917a536fe7618af9199e16cc2db8125195e16945d984251b7e2e940948eed1e4e3c8c5e9836d187e12fc2d28bb31e0215e47828b8f0ab639d454a8a8d155e37142c083fb1b253c161c18d6301122a1c5d28cd49b7f2ecc2128c1507062e946df4bfd8b4a2ecc212850b07b62a540444caf8b4a2ecc2128e9b182a131c2648cae982b2e5c5d9842517822aa45c78d2d1e0216d460a8c3f17fa1682657cbb3084a169474d8caf0b6a147c5c78089174a2a52657cbb3084a3a6c0218caf1e0a30fc5fe85a100460222782c4251e022d345c78bc0995f32bc7828bff1ce537166b08dc51ac52e7e5cf8e5895f316542db4ccf9766333c57c81230b4a143c74b85b695f310a457c4ca985a215da627cb890b5a10945d28eed04e6313c7914c53974a16945d9803b020e16846558c52999f333c2d64d1d807616845808d1c976b2a1c5da4c7798ee303c0838e22999f16dc6d881250b49313e2c08b749d8716dc2ca81291d8616b462785b3174a2ecc0a48d230b2a15dc66785ad084a2e5c780814717a63b346548d35140e376c51e829114363bfc5978a9518e22e3c5678ddd02423752667cbb30b5a10946678ba5020e2f4c6074ec3948216dc2ca8bb31a46051c09485ad189e16cc5d28ca98b2a2ecc2d6857919323c042128bd31d9a3c8c6238eff1952132410285d51d863b046648a611e623aba654cbb318de346c59785a117322a541c78b8f0a0a35146548b13150e2c746cd83f91712332419c8b4d1455293e51a8a94989f16dc6d881250b492ece5d985b6978b16445e24cb38b4a14346594b49988e11145a44bdf97be16f26d7cdaf18512ed65578d2c99232e242c08c90981332f42aa4bb38b2a2e9409481250b4a2ecc6044cc38ad23672604c1250b4a30243168cc3018e2e945b54cc3998604a42d64cc3974a330c5da8c4f024a1694604862d02522c825daccc3024a16946048bb5149e18b42d3805d02522a245e98c0f02222f92544c5a7188e04a412d85bd0a1e16cc285862d18e201745448221044a3b7c2d48b41088a2d242d58dcf17a62f2c55c8e1514a6293404880db17c606dc13f812104da375404b822b158d293e09481250b4a30243168b20948f291c5278b6e9987169c5da828f024a1694604850f0b66))) (q (q (ReplayFast.packedGroup 6 0x16dc2cd8eef1cf20f545d983890b52311c5858d1b1d1e3c345198d15041602241588b9901e20a141448d45190e358c2828dfb163d3c362248e8f188e16dc2cd8bb31e1a2bb41b78ed9182602ea731c07d00de398c7078ec8984f303c5d9820b040e345452d821f1d9134562d48d151572309c7408d629ddf16a46238bb31616346c2db859b1b6a2e5c5d28db9024a04a4090812d16d20dbc7778111020e00ec02180390b4232ac2da8e131a8a350c6388aab14c216ac5808089011e01f40398c8b1402056c6bf8c7b189632642bc857f050234b45d78ac8940331c462382b10a1e16cc0ed827f04da28042de8b651e3e29947414a6196d20dbc2d48c471d1e11245308bf50562380c14482811d512fd6264820d17e93bbe2db8ba51766166c0948b6906de04946dc85a91616346c7778c71047e090c54f8b991a86351c1c88b9d1bf616ac5f38e8f089201f45ba8c991dd215e2777c5b7174a166c0948b6906de36e45cb85a9188e2c2c68d8eef0b562f1c6078c29011e398c2bc809f00fa345464c8dff147e0ac45c4829702b637a463d85b3020a2b5a777c5b7174a166c0948b6906de36e42d48c471616346c74784491dde0ac45768e031482303a5cbcb9704b62efa68bc4c9041a345a580cbb3099208345e385b3160200ec0218c830b4216d41a18ebc96172ecc585805d1bbd3bbe103820b08923a3c2db859b1dde311c5768ab9143230a254fcc470112024c10582a7178e34542d5844915d93af675e84a71c260ce454f4f178b6a389478b8d1d073a34b2641cbb30076320c6364d1b8b6e2e940948eea95172a2c0448d1b17322baa5bac2711dda2dd25cecbb317fe0e3c5ce8c169d533aa42bc4db5976610946da4f279e4e34ea6dac5991b7236d42cc8ded176616646da85a502523b6a6dac27d1b69314e1678c0e97bf0bf41798bde9b6b16dc1b98db518a53c9e02f8223181d34ee69d8c4b00a630a25bdcc99056e15ea56bcad716f538be5d98b211522311c7178cc89b6b16645d985271b6a109479383871a3216dc60885b316d632b45b385690afd2dae5d98f27072e16841c485a50b3236d421285b7182216cc0138d19070e2ffc1ec8b6b180237dc61280889a332ecc79383970b420e242d2838717fe36d421285990b6e30442d980271a3230f466f85b51b3a12a46568b671bea381c6064cad976613242638cac9beb2ecc1cb803b0b4130f65d984251bed34665d98f27072e16841c485a50b3236d421285b7182216cc01385ab17fe149c1ec8b6b18022f4c68c857f1bee30f466f85a90b6a12a46fa8b83156e303462a81a51cb93c9e0948bb31b6a109429383d90b323c9c7918b6b1d7231fc2db8c11180216cc5278df7011213245e08aa90a1614045d085a5079e285468c4c7f97660d941b183cf08660fe275cc59907b236d45d98f23188e10945b58f270a4e16ac75c85b7182230042d98df70aee15fc64c8c7f1d82293c5e18a5b197a2df25e1cbc31b5132f6056810f1af92df62bf8c99181e043c08b8e2318f62df40a38d629d833c8c7938ec10b0632f4272853f146a022263fcbb316120b3c1fc8c0f021e388a75cc5ab17660d8c75c8c7f07f13ae61b28eb91d6a15fa6dac27d1b6938be71785a89b6b2ecc21283d90b323bbc5d98db51bee3c442d283891de202245cc8b3e9b6b16dc5d98f110b4a0e2429385991b6a306c2bb8c0504ee2df260dc37318353c467788bb31e2232e46fb85a11c2216cc2db8e39008630ec6078e1d1982327a61dc22718753c462db812f1e21306e2cc8c1b18753bc61ec8bb31de216941c485b709922e141068df70b6632cc695850d0b4200ec7724b859de22ecc5c2820d0b653bc6778820d197a37dc2db85b31a5616cc52c85a11c7230fc61d4ef18b6e048c7884a598076016c6148c0f14b23bc2612cc250b6632f46fb8b6719be330c2da4ea99d522c82659c5a508420e3c18d8cb29a5716642db84ad1a55314e629805d1616016c2d08b4f024a1692629cbb3084a32145d28c53197a154c74585b3152a0222745c4c30b6d314e5d28bb3084a321462985b3041a38442d2850b152a0222629cbb3084a16647768ba50a12157c13b812904ea04947918b6918a60dbc2db4c539712314c7458c0f1aba16145ba8c99059215e2772cc291dca303a642cc85025216b2766cba502523b32642cbb3084a3214585805d00b634e42d0838f024a1692642cc85025216b25bec57716fa15fa642cba5190a04942db85a5025235aa642cc8514ce3b3c2cb8ec29d9f3b3c5138c6f14ce2be42cb8bb30b6e15dc113857f197a10945d281291d362da4272808918af008c54a85a1171e2adc62b4ecf944e32f457c85a500560222513ca670b2e32147618af914ce31bc09285a5176610945e08e9b171e165c5d281291e462da40908eed0ab22e2464285770afe0b245138ec11d9e15a45ba85bd0b5628c41338e151c5216a41fe8d6317fe0e3c70685a09c5308841128e631c5229141158c7c98df299c57c8c8518de3b4a76fcf071e4531be65e8c6f0b4a165c5d98425174a3bb409485fb16d23c8c2bb857f1d86089c76f82250b6e0b241108dd10b6a16a42728b4916362f147988ab918e214146e78a53149a024406d8d9717c62e642d0847b181a390a769c597176610942ac8b89178231c45338af9190a2e9477681250242) (ReplayFast.packedGroup 5 0x30a460785ab1c4631ec04f83f9028e2f2c5848ddb1812291c2da8a5b175137ce5d983891be62e6c53c8d6314fa15fc64c81091c45321660185b70b362ecc6dc8ba5178e3214094812516122a442d285bd1be60bc47808e091dbe0fe41f08b8e980716dc2cd8c030b6616a45858db91bee2e940948ecd022a2f4c6ed8e63181d300e5e385b70b3636c409285a4961716dc2cd8bb31b722e945e38c8502522e5c0928ecd16122c845e985a51b622c2c2d98c0309fa3a6c6ec8cab07f234846918579177e10d42da8f270b55348e5d98d231962314a5dfcbb307f234842db859b1dda36e45df85791a5a326421a8a8b04123322655cbb3070632ac5c781071e0d3a6e5e385b70b3604942d28db10b662c2c5d2812917a62c247668db91d362d3c5c785a100763c1e6298f0097f7166c5fd8f071a6e39b42384c0397f6300c54a84c901112f1e2db859b17662f1c58482f905fa0bcc2de8ba51b7204945ef8b691dd62a442d285ab06de16a45858b01011e2efc044807d17323c9c2da8bff07f2350c6a28a87155634b25ffc5b70b362ecc5e382f90c2e0bf417985bd1b722e945ef8b69024a16941b78a910b523bac2d58b0b1602023c03e8f270b6a2ea42bc8c99177e17ec5ff8383071e32ac69685a1020e2b647158c17181e37fc5c68e2e9e4f010c7934bc7978e04942d24bc78b6e166c5e38ba502522c825e3c5b70b3636e45e38eef088a16ac226844f188e2ecc5858d1b0b6e166c01d80430b4216d41c78d17174a041c0928f170b662d047118d7d18f6358c0568147165e384c7618c57152a13f469e4b4199322d0262bcb0b007616847098bb3071e010c2da8f171a6e35142d98aab073a34b462b857e9a2f16dc2cd8d1706de2c025e3c5b70b3636e45e34b41968215e25e3ceef088a16ac2288c471616346c2db859b1b6a2e5c5d28125025204840968b6906de303c6148bc71c2a3a2404f8d9f1c4a31c41248d37197616ca712c5bd161638941fd83a9073a358c597808f13fe16fc136827f145a07646aa85b51a5a2dea712ce251a8a16cc5cc809114063a326cfc099013e16f45d98bff071e32ac07e80f702e2367c5968d6f04da09fc5168d549adf16842df8d6f003606a45e18ab89ddf3bbc08a85b70b363bbc73c83d517660e242d48c471616346c7478c710492092c64385b3173232ec524820b054e34546138f0d0b553a3e2db859b1dde39e41ea8bb30b522c2c68d8e8f0b563b9c0478e63181e0dbc0948ed89dcf2ecc2db859b1cf20f547738bd106de04a476c4bd1961630a2613c5b70b3639e45d9838916161324106820b040e3b9c61385b31a2a0dbc5e88d249d1f)) (q (ReplayFast.packedGroup 1 0x2ece5d98425024a2ecc2db8bc7180632142d283891bee2e946da859b1b723bb46f98bfb1b6216cc0948b971d9a04540848a9116422f4c5e48c631682) (ReplayFast.packedGroup 0 0x4a42d68ba5024a169421685b717a6168c5d981290b59)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000100000000000000000020001000000001102200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000100000000000000000020001000000001102200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000100000000000000000020001000000001102200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 49, 56, 60, 96, 113, 188, 220, 244, 249, 253] 0x2210000010000000100000000000000000020001000000001102200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
