import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb355f2bc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcb58f240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac668cb)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141f5)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108153) (leaf 0xc758730c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x104147) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101163) (leaf 0x12681c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39462865)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x1298a2)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2402803004003004)) (.fork (leaf 0x10d1ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x20220438861) (leaf 0x13583a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdc5b1360)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x111197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104169) (leaf 0xe75c738c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb956b236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd8daa248)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce38c51863)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd219431825) (leaf 0xdfdb824c)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb155b2b4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xeadce252)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ed)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd45a1246)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12781e)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdbdb035e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x121812)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac678cb)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe6dc638a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2d459895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc53897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdf5b724c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4346)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439853) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbf57723a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239462865)) (.fork (leaf 0x13a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe7dc838e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x1101a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11018f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x133836))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd9dac248)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xca58d240)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe5dc4250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe05b924c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x123896)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518f) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbcd722e2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcbd9031e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc6250)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124898)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c71863)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xdedb624c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe95cb252)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x1358ba))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee39c5b8a7)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe2dbe24e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10616d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d18f) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x104177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x17a2d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc9d8c240)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1288a0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xdfdb836e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11518d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161ed)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd4da2246)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f80e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12789e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdc5b124a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a472865)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe75c7250)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10c147) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdf5b736c)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd65a5348)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc758723e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdd5b324a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1d239c728e3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x129822)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11218f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d452895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcad8e240)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c668cb)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1f5)) (.fork (leaf 0x1422744c821) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42e5178a730215027604e8563145d0d4e6d28db886a338140c08e06868b3a3c1a2434f945e0a040854349954a11e21a3c6cb146d0c461888e98868b0c4474b433792462484527432d93d6278c527432b93d61cac50d43298b02171218fc9ed063d0c9e0518842864b21d451f4323946610c416d43219d061244742431f8ee6210a188ce93032e3a5217ec6910d1e059a051c81105f9006600c80a285ff28e40f9825285fb203c0b341d183a228ca09bc137029605aa09cc13902d50bee65982271969095e12b8a3885a30b4451e425384a628e217ac81502cd0bc619b8a3a85d3065c254409d813a159451b425d94720a0412e42e788ea290a172c2ef05d60592167c2f3059d0b8e51b8159043d0b863b8884285bf0974549825685bb212c56e884885b7072c51942d994761e9216bc897113e293a16ac49713fa28da169c88510fa293a168c2ab104e215c0b542cf85e20592166c113022a05a2165c9d9138a11e2162c7f70ff6059a155ca3d1046055c41342a989161a8a153c34d06960592152c395147e0a8e3fa887485430cec1a08168853f3ad476242038406346214ec2031a2d0a6e1018d148533080c6894297840634420d1c1a3184d0a560d18c248527068c611429183463082147c1a3183d06be0d78c1884e706bc60b4271835e3052135c1af182509a60d78c10836706cc5fd426383662fe2125c1b317ed09160d98bf4848706cc5f9424180162faa0f4c1e9173508f60f48b98846b07a45cb423383d22e520d8c1b116f5077e0ef8b6a8453077c5b441e183c22d720d5c1e116b5069e5a681a703562cfa111c1a7167508865168518842b28b428a42139452140a0a4ca270291028651580a08117289c0454211911228fa107c2c50eb22902106ca3f15c621d2105c773122508260b78547100614ea103c10b145d081669687751a5d080e68680011a1d08060e38a3283ff2644519805f147507b646d88dd02cd009e1838027061d07965b98b75036b153c51a41b397de05c45f841af981a303c0aeca3302ba186451b41a9985230ac0c98a328347306c0ba8c1c83432f6c5ec8a7d1761002e5cf800b03ce07a45ea81a117162e6c5d5800b03d206c45ea81a117ae2ef45df8bb1174e2e640f68b8883432f1c5e28b8114ea2e0a005c1ff040207a45ce81e7171e07945bf81df16e206d40d181a9035e06cc0d0800b1d863b04580400b80162c3a0d0c1a1163906ce0d98b26835f06bc59a41a983522d120d1c1a316a906d60da8b6284032e7c5d741ff83d2079c0d88bc117862ec45cf8bab17362e340f6cb7b16e629c45ba41a7834e2ca40b68b2a834f069c59641e9972205cc5c941e7836207945be41b183ce07a40d881ab034e2d3c5a88b49167a2cfc59c8b2d01f22caa0f4c1e116bd079e0ef8b6c83cb07940f081b516c107960ef8b6e83c32d5c0018b5883bf2d940b78b66836b068c0d88b52834706a40d18b42835306bc0d48b32835f06cc0d78b24836706cc0da8ec11d7e2bfa0dac00b161906ce0d08b1a8363068c0d58b40834706a40d18b30835306bc0d48b22835f06bc0d88ebf1d7a2bf20d8c00b161506be0d08b188357068c0d38b2e834706a40d18b20835306a40d58ebd1d762bea0d5c00b161106a60d08b16834f068c58f81a703523ae475b8af68353002c58241a783422c4a0d1c1a3034e3aec75c8af8834f002c58341a3962a06865158b108017289c581400980122acc005419980122ac4005419780122abc005418380122ab4005418180122a9c005400780122a640054005800a297c0034175800a29740034173800a296c0034003800a296400340018002295c001417180022954001416f8002294c001416d80022944001416b945a28a452541699456289c5244167945228b45234165944e28ac52241639432002a0b0c99f0015057e3c1800682af1e0400341558efa001a0a9c7430015053e39f800a829b18c4003414b8c52001a0a3c625000d050630f8006827b17bc00141398af2001a09bc577000d04d62b98006826715c400341318a6a001a097c52d000d04b62958006823314a400341178a4e001a082c525000d0406274800281f7139c00140f989ca000a07ac00709c60012078c00709c20012077c00709be0012076c00709b60012075c00709b20012074c00309a60002072c003099a0002070c009098e002a06fc4c100110376252800881b710f400440d988760022068c39b0011033e1cc8008817b0b9c00240bb85ca001205cc2e3000902de16f8004816b0b6c00240b385b20012058c2ab000102be1538000815b0a9400040ab85460002054c2a10001029e14f8000813f05d4002409182e60012046c16f000902060b6800480ff05ac002407d82d2001203dc167000901e60b2800480eb04e40004073826e0002038c135000101be097800080db02f4002406b81760012034c0b90009019e05b800480cb02d4002405181660012027c0b1000901360578004809702b4002404981560012023c0810001011603e8000808301ec000403780f20002017c075000900ae0398004805301c4002402780de0012012c06b0009008e0338004804300ac000401f8052000200ec0270001006e0028023000d005e0028021000d0056002801b000d004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x34da149c41b1a890a4620c8d5284e309c414882051a690a4620d8d4284e310646a8426b84d609c41028d3284e3106c6a0426b8832353a101c20304d6113c67e426b800e342a122c29d048a113c67d4245800e3422119c29b0466113c67c4233800e341a114c2990452113c67b4229800e3412111c223052607846028270844706a461841e583ca0a441358245180507960d48c2e835708cc20681e5045206ac1118428872b182c51a42ad915e28bc1ca88ab147502d6000830f004e02d4156408382de030404d8082877b270c219432b9242248c1e083bc86530ca4517400980120caa088c27f0e6500a633f8208804728bc0148023022113c62ca8abd0b3511ee51a86ab157e1aa223aca4308f62a4c23a410b8216043a05fc173017d11e623c8a4288e311c452144ef88f6290a276c6c9146d13ae3628a3689d31a9c51a44e78d4a28d2272c6ab1469138e3638a36897f1b0c51b436986d228f20c1c183134d065e0cb8a068333066425f44e18dfa28e226fc6f9147113764128a3c89b70574516861a8143027405044d980020ab21e6c82714790e7e1e68a40827705c409d436b86d628f21b6c36d14790dc61b88a3c830306041cf436f86de28f226bc1750c6513560b7808289a705b401643d587aa29021e5c3cb14810f461e88a40888b060c22241c9839228ca0e0c1c1146106ee0dd8a3080ef000c03b41b7836e28c20dec1bd146106fe0df8a3089a305c42f94219843228da10dc21b146d087610e8a3686630cc451d44cf91f62902266c8fd1481132e47f8a40899306645094339867228ea197c32f1475131e4d98a42898b002450d44c3935a290a260c6ff147112f63518a34897723d452044b9936a290a25ac9b1148512be4d78a42821304245174107820e28ba239c4731485096612c8a3884b7096c51c42df85be28e2254c5c5145d129e0b7853a894b16fc51744a38b8e28ba250c5c3145d127e37d8a3884971bdc51c4235801213120f0c24b046a2f8c0d08bd917b62f942ea8bc717962ed45cf81e0846b08d424f8235173e07845db8ba1046610340f28229035610a41118b3714ca2ce224fcbb1176a2e7c0f0449d84fa097a1d8cdcd0762373a0dcc1b91461083651f888704190bde17b82f902c9126e385854d0b2d0636519818d02b6080224cca3f15be0f0a24bca3302b207540e843a5874a0592086c10d145d12364b08ae0885310a45a5432186423a22245c3211d0d08d611a8bd083cb07945bb440d881a2e12244c98912c1120e51a86d30d4d11de73289931ccd0d0e6c083431b0511a665986d7196911966e688591b9d115613f88a30b7a0422228c00502d1113e679827f19e1112e6608cc3196632d46538a95193d111e6c087e71b05110e3608a368883222444182ed060d10fe1878a63061510f6160836880c301842888a2e839f073c519443b937e26ec5274433948227144e48a3d05820f32217c85510a2293a146ca410582121c1e64285886205f4205427f84fe0a141468a32850b1cb4517427f947209fc1428a370e6228ba215ca3904ca0e5a12aca3904ca09540fdc1fd03f6059219ac5610b7d09061bd88591479079e19a8a3a836719043218166836328d43558ac90d4d06be2ff86a28347200c3ff8166801710ac21781a3035e077c60581b300162e7c0d88ba7048206845dc400b848206840f38bbd17a6002c5f6442f835230d2215cc471871098e0d48c3283bf098c215823517a6077c0f38bbe88572fa411a8bcf178a2f1c5f38bdb14fe2f6211ac1df17762e7c0f0c1a71745077e0d381b11751069e11a842b085e077c0f08429034d10be0f28b78885710345c34429885610a45178b470a222d22215ca3b14662d240318b4688532d1c0308b48800f33fc0038d00883734ec0028d3c883328fc6a487aa882b28fc6fd88a31bf10fd65188e5b084e3972190c3211d0a0fa4741432194820c8474283f51d050c861908a42847b3a940cc8ea683d33ab40048eae83cf06c45d681e9081a079c5c541b1847a10540f281b0882b10345c441a9985206a451c86451855085e10b8a36881f28cc0ec805305b510365c0809d170510265ec8bdb0bca177c0b541cb9af6363c6c88d811b0635d45518d6a838f28cc0e3807b0395101e0b98168880b290c4e18679136510063548a3487b738fc1ed8e4087ff057404e86bf042d0ff652088fb15b223f21fdc82114790fe63508a34843f087c51b43f589120fa452043f388ee290a1f8ca4313da23344d643ef8f3e28fa1f4c9d714690f9e2e7816a81770c3c0138a4107aa0f3405d808d02d102d605a816880c3018451943df818e03240b243d9875a0eac0b243d394760cd419c8a6b115e28ba1e7ca3d104e2b6441443c984aa097c54b8702878f208c51e43c591ee29021e1c875147d0f062f085e3149d0ef64938923124224940b585db0bba293a1dbce3f125239021daca39050205e416f43b3996608c465a42f5902e0bd2190ce831d0a0c844e38a3c876321a4431816a839b2a140e643af91a2233c0b34333866628ea1cecc6518f5043e0878a2e873720ac51e43998ee2059a1cbc25514710e361f08a4c86cf28bc140811086cb39bc0c18e7086c728bc13e811086c328e413d82fe86bf38fc7208937127205aa193c77313da0c9a1adca2f06b30a1c0884355822228ba16ec8a105b9)) (q (ReplayFast.packedGroup 6 0x183623b8e39083e159c28884150a2f0c4428683450c1d12fe25f8ad10885088e33d8a34801708f428b822318961864306800a8447088c00546198bf230da30ace1111a6384a11ecbfd047a2ff45ff8145146108f6520839517fd06ae518823d008606aa308cdef071637b2307cea303d118360f081de8ab7156c253458983aa16222e5ca39018a172a0aac9ef119a26da02dc155123500c602d80308953231c4db40318062134a252c4a9022e129225aca4313e212d22e0c1b50a9a0dba27cc5cf09f21704305cabb0b29083e51e820f0c1315341e3439b957a0e6a271c609157628d436884e28c1328d436886050801052e25e814b09d10e2e1c588951479181e01a84d282ab0554489460388fe11f22eeca3904f61772300c09d042d123e71c85670bae107e7248e2f1c6507ae62f81eb18c1079662684f2834f107c24781988343069c0d081e48bfb362c2fdcd5f1ae917e662f81dd18c117d651881690aee00e42d445f39c4638ca0f8cc89192107be0f781f102c902fe04c80be8be332cc3708cb48bdb1b3c2f644ed946e1b4427645ef945e0a0408345ed8daa293a2f5cdb50bd337146eb45e7906e0f322f1cdd71bc9178668d82c31a39177e51c82810bbb064412942c98592136217fc27d05fd176e71385d99c6e391a120c24102d1175e2b484150622143413183450529172e51c826507691726369816a85070a0c52645c79922329a2e2c547094d170e2a184a684b328e41298a8904b1170627c85cf0b3116fe51e875713aa0f1a2dec55d094d0fa64ec83e9147904d625e8135080116d62e685490b2d0d1e1a38a368587083c1618a3c8b63220444783368b57105c01f830684330864542821a89db185427643a5890e0e922d4ca3103762a040e0459f86122a7418645558c0a05aa0afc4cd02be0f12271c60509cd0d1e2aa86d3068e2b2c2714591924a249c0b5458f82fa28c22c6c27f04f613820e6ca33039a0b6a1d2c3e9095d0e8e1d183a48b170ad426c4589828606fa2c2c0350ae9160e15c84d88aff09fc13d824a8afb05e40bf824a8af70adc0b2813f075207dc2bcc15b027506de0db8a87037115de0ea81d902d115d61608421060d15ce1d48491890e11f21f4c3e9092229022b8ca3702b208ac10c456f946200f40ec81bc832b00cc0ca84d28a4728fc3d4427191120e2c51e423389fa148c65f85030406334c11984190a5232ac1388d610a3a14bc66082971b1a14ec1a98cd71b4236cc12282911ac635e46c78da31b6a14dc6e385411bae153c6f28559053215a470c83111c4e09cc71b81e91c8e0d1420a850c84d709ac6e1456d9b5a370a2b5cdad1b7d14ee6c38d9c8a43001c6b8451d9ab635c214bcd5b1aed09c614b827088330a5c20c45039972333a27fccb919a913f66468ca289f73234654426984d231ea016c02d18ad13de61e8c5689eb00b462844f3987a3142135c26b0a0636ba135c22909fe367a114c20509fa3622102c00709f635ca003c205045209ac0038d22840b08146ae4229886608a427b8ce6886710a427a8cd0885310342798cba881b0a3c2198ca4851f0a3c2148c8e851f09a42068c7c84d306a41478c66835300b41348c52805b090c0d48c3e801f003c006816d00b60b9401645159022150c0b786870aba14ea283c8b10a0d10e64cc852087eb282c39b43659416187214fca0b0a39054621c8150834f069c28a41e5834e2f2c0f283f517c1090e0d38243053e2f32190c3650641142e28583208a230d9428845698a1614422b3ce3d1c99159671d8e4c8ac738f472545599c76392a2a8ce1b1c59153e70d8e2a8a8337a414d453f9b96377229ccdc91bb914de6e58dda8a6b37246ed45339b4a36ea298cda71b7114be6be8d928a5b35fc6c9452b9afe3652294c2931acd080e66d82028a4f3374101452599623312291ccaf1989147e6588cc68a37320c64c4519990a326a005c00b18e5145e0058c708a2b2f2c12141a78a2a069c5d2451597422eda0f4ce9d03d10a5674d81e884e73a7475042639d363a820efc1df18b5088e0ef8c588017077c0058c5c83c3088c62041df8a2a098c14a827303c2077c604451584463112289c223188507a674f81e886233a4418843219d020c82288ce7f0641122e73e848a8a1b39ec24543659cb20d92285ce5706c90f0672a83c0882b394c1e0429d9ca20a7214dcdf705350a666fa829886a337cc1a884151bfd0d461a88e0a8a07366c27fcd8509fb35bc27dc2051ab10a4e6958292852334a414842719a4e09c220dcd2504e11066690826a840b001c20c841b1a3e0814698441b883634fa20cc4191a99080e6778202848b33b4122423399d608ca227cce904650a5e6728228800f13dc14b800719c6113c67a4007800e340a27bcccd09eb32dc279cca10867322c214cc79081b318c147cc4f04d306a461d424397be07920d4c3f503520a3c1348c0117ba090a0d4c1a918590fd65e4829f97422eca0d5cb39035508f659b81aa83d30a7c0f4823d1d5507a60f48eb2853f0a7c1fa823d1d510fd60f48eb086cb0d9473683f51cc50d961b28e7687830f0473583f51cc10f061b28e74853b0a7473483f51cbd0a761b28e7285370a6c20a8e0285370d44707429985321054700429986a23832149c2930532081469c42998836351a149c4191aa90a461488293040a) (ReplayFast.packedGroup 6 0x20d43a185c303d91d0e342868702cd07b60f689b68e83185c26841558cf205521f5c43707d6258239fca3f0f3d1cf6521881309851cee1f48487098d109e2138a308dab28dc4f486d509d51cde670871b19bd077e0ef8c4d18a91cd671f863d1c8110de21b899114751cce51a89c3097912ee25d8aef07890afe15f83ca8e6315842524031831200c2341c68314691cb60ed81d7149915162a284a68e5307ec2b9813a8d8330e427b8a3118d231ac2fc8c4b09e517864fa84c485ff0bfc51c414b829605aa2a8c1b50b35153e0ff82008a4b1d541cd42239b160d0c111439794720e5c53d825a832f272c0cb451f8a4a147c6598cb51956327c54a8c9c88eb15cc243847482671654099859282632f145cf81a0825b04c409684a28a271e5436043c98792137a0c7c513031d0a6e14d818e889f0a6c2a7441b889e106a0efc1df18dd063e0c785508527063c7144291852217841498d688e430a446b2471f8522358a14ccde7053110de21b8a328e371c7c51a46a38d4628fa162c0e9058902fe00d80be8db71b6c51a46538ff2194a38cc7a7147d16262c48a308063030c01844e389c628d238ac42114611c4633f8547094d065617981948e1f202c2de463d87ca18f2129c2531471069e1c381a6811706d404544f7883213da16fc27f0e4e0b7a386ca3f110e0f0a086ca2f01320432384c9f713f228dc13e821a8e0b05c40b2466d8cee19b2380c33706561c5c2cb44bf897e28da37fc7a90f4e059a37ec7f511a615cc52189c50df727b425c410f945e043c53d81088d4f28bc14086a681b7036c52646f98196135237bcde50531134e46988cd08e5017602e84d28de3290c3d481ed098512d625a8a428ddf160c0b244b58ff2271433c84b48dbb1fe436e46eb8bfe1342374ca3704f6056c10f46e7924a1dac48b46e393a6132236ec1ed0ca51b6e2fb86d109c9194e4e286790ca515ce1d383a902c912462488573074e05921fcca3507f212f2336c5470cd90a8e51f888705451b4e06580cd02c91b3e289854e8d9b06a4134839d0bf2312a1c0c38108ca28f2030c06114651b2e51f880d054e28f4450888707851b26517810d14d60d52318cdd306a318c46f183508d8f04842ea8a2e869f28bc02f834e8433086451b46c58e4e1c0a361c6a508a91b063d5879f061e187c51d46898d161a240b343819b9a0e046e746bf97b62f640908627145d1af651f879e8d77127c56b84de8bc737142f182988d6f36045518d828d6b28e43d387a90d52059c34484de8d57293421681db05b51aa63d381b28d4f017c08446a580be28ca32cca33032219620e0ca310382299c0df43e987d228d2351c1670f4d1a8633b855f0b851a7e5cf81a1178e2f1431380c51762090a105c991041517162a186770cd90b1616285c487f32b441fc4695817205a2349ca37193a11a46538cbc8bb7063c2ed467b9c8e10520e5c1cb0c3918263048a3c8ce30ecc17d8a4c817f0b3405f466f900e202c0b3466d9016157c253466b80660c1a225ccc308963274653425384b629e412946699182164448d4667947e202445084988ccb332c1288cc8871b38fc72083db0719198e659862b196919861858a9b061110f61388887087a28f20a2c145146118f61f18169126e18f21c2c3851499197e13883c28cbb375c7238de51c6e0a6432dc18f1c4d196621882008caf2a6c1b6454b8a9605aa32ac10714ee0422329c9f1136d19462a2875102cd193e51e837114de0daa221c7270885193602a810a8c9718f40b446498e1615342c9463f9462105c31f46478d0227144db46458d0228d231fc03f037118f6001816a8c77290416080ba8c73270c4db463780be28ba31ac3890b55184651f85230f4e0bf22ebc8c113da26da26ec70f0375128615a8164872b081c0258106828b05141ca8a40844735ac51d8d8b1b1a111c6ab851c83eb088c0fa8a3687cf17341f34081837202040dd448f945e128456084a288ef0aec1874063817a05a2030c06300c228ea1cdca3d0736137211ec477091d078611e8c4d146628c461c85f903c23154634454188ee175a285c4770a15144e3088540853b11dc14e43518c220d4220cc23d0a2506ae2f08418800f08f42f081ab000e35da20dc5e1083510a611e81ab08523352148c5e1052114a62f085288c6708f40f0402d835608f401641df847a077a102c23d0bc206ac1024521835608f42f08520881b08f40d5840c845306ac11e85e10452367227ac1ab047a13d2219c23d035610ca30ac1ab047a10a46674269847a06ac13441a9847a06ac0d44243847a06ac12141a1847a06ac0d042338c2a178423b861104650a3e11e81ab051e32a228dc00b0a351466005851884d708f42f081ab04d515a623b8568864311dc190451188ee14421e0c4770781105623b84148aa318542a8454f8c2a153a14cc61105310a6e3088deb053518c630a8e16831f185470c418b8316063c0b2462f8896321c648462d92ce25b4527462b8dca1b840b541818c3e0604526462992aa137a304c8870c1100ee1a0803b0619189e5ed85d517b1189651c81910c4709ec12d4621835608f462682688c3f0cf419f8a4c8c3b28ec1a18d8e8c3718543088e1f1ada28ec6b08d751b22368c6da8dc51bae379414c8e191c4e18347118e1706a2378c6e98dc11b623684307c3431b15))) (q (q (ReplayFast.packedGroup 6 0x1c6c2c943d18cea184a1e5c3d115520f2a40bcd57147635b41a1853a8e9b1afc36647379b02360c3a687368447355c111414b82961f0e3e185928c7b24e431e4803987228c45198c4d0bf2200a40aca3104ca02f2408cd750625203e51f8794817b28c401f80bc900f335c12246958ce61c2c270402f805e1a52402cc690f710c16182830688ef0cec23b455b8a8e156a189cd8b0f790c161898304900713cc1ce47ab8f5628fa1c2c61f070919de51f82ad06360f0c13887d6870b0e143eb455b8cee156a3fec7d31c811fde1ce8c92878f23c447783c68fe70e7427e47f1853a122e24583448fdf35846ba47ed86a2357c6e98d751b821fae6c587e98f7a36c2307c60f0f790cb619689b68f63324c3d847df8cb639e43ef47b1993a1a4c65387b08fcf334c20d47e5873a324c65347e3807a0d0418547e18dee156432d87df9c6e1f7672384150a2d1f6e0958a4c8fb317f43de47d7861e299c1864433886606aa3eac5590cb617662ec85408fa70f8c1f281688fa338fc4948e408c27185c375419580b2030c0ca45f78bee184c3ad41f783ee1e2214fc29f0a0905564e28154801f00cc00747118aba1c42323c8cd13da191a29dc51d0a751f3e33a867702cd1f3632a8a2e8daf32cc36b8cb48f9728fc37f40d581aa0c1a3dfc7cb147d1a2e34587be8f971e7c51d843114651f260b886fe8f8f07d40f984de8a4b28d40b38a330cea17fc29283b48f8b010c06747c3825e165a0d7c54d13aa06ba2fecd6d1476355c1a185fc8f83221c2c947bf8abe15122dfc54d0b7d1ede36b81688f3301ac0b447498ff21d22307cd6d147635846ba860e898b22b4262477b94821d543bd478d88de152a3c2c9f7041511ee3c6847b0b2d143e287848e8c071e1451c425b84b628e213ac4930c05096e130827504b51216242853a8f2f1edc0b3478584c209dc12d47518ea2182239bc7ed02d500965ec86bf004a05a206dc50d0689033e183830b019e036a23fca4308fe124c23c470d8fea228438645318f2e1e64298423d8f3208f2366c785173e1b32306c7990c19186e3cc87970c3518863c28b9f0c4115063cc85408a771e5c29d40078f0a2e7c39b800688532e7c3c284288a671e5c29943538f2e0d4a016cb9f005912165cf8785090910365cf8785081913d65cf84f488672e7c3c284328c2b2e7c3c2861484d32e7c3c2826883432e7c0d042338f321e5c119439d8f0a0e72147c785173e0a3a28dc7850a35002e3c2800b1906326a135c7970f0a2e7c39b826a86231e6418843458f320d123dec7971b411eee3c28c808f731e1463f46d18f2e368a280c5010da20c3a280c8910a02164a2dfc8910b7d1d1e4ab870289e3153438584f1025e164a278c70b09361d1c27847b7875e185c4894229836208a23b3c15d041513be52184ef152211ca09bc2ab026d1b461c587668b931b442e447b5806a003a3d9c09902111d1e3bb847b87160c1a09dc13f027508a6274847b07d21d1a06ec39f01ba0f42102c7850f2e2e7c102853b0d6e08a228bc7990a22145a3d8ccbf191213f23d7c04906dd1eb63c28b9f09ea0e7430c82688f4b13fc20d47a3946200fc3ce47a1953e0c12157c16905420abc186479d946204fc05ec4210371027e05e809f02d11e6e21083048d6f35ac35b8d6c8f333a2c4fc8e8c8f2f365c51f880d1b3114663c28c810a31112e656844a8f23290c46684c68f1b165c55b859a8daf1b5c1178a368f1705fc5194137897a04dc2744789827e15e23c3ca3d0fea221c1e6478598ea07d463b462f946e327c655862e8ebb290c3ae84708f07049c08444839c66374c2414781807a0d04330477f858215cc00e83068efb196c71b466b871219aa3bdca41124a132a3bcc50303551db652082c10ed91dde0218a308edf28e413e86d304b11db624383d48ecf010c2c94765996608ac65a418784fa061c13280c5096e097a3b1c577028606f23a5c84715d621120d4cb9f145e2f1431381a884872e7c12146839926329c3a541f583ea1a0c51c47618e3e35e23afca3d112215341fd475d95520fca328c67d0cfe059a121c2430342189c5e3439b947a0e6c32883ce8eb71904268402b92322b7448d4025804a00ac1854759883632f466945dd80e6085a241c3511c45088e14b82228297120c0a54527827e0e7a033c36900ce0dc220dc737083506ae39b81aa848b1cdc12245218e6e149a101c7370405081639b8204890b1cdc29042298e6e08a2119c737046501ee03d8079037d08f671782931c6e08f42b38e230a82387c1db8e4685ab0b541054481890212143964199890a06622edca39096e1772298cd5f1af6072c2958da30a6236d429a8dc50d9e375c2ac86f70bb615020e5cd7b03951d4e517805f0bdd1d3e38587028c57232c37541f19982112c23481f08847108c46f88d3073d18963158a348bbb28e43128a790bb917c62f88a348e9b36043f98d828e9732fc64384fc8e6b38fc72089390e691d264e085d68e8f0e7c0a2454b8a9628f203eca3704fa086c03e82168e8b20dc253408d811a0f522a5c54b05a1149638d84bc88df28f4429852486c728bc51b809904fa0d8c034821a88bf026436442cb947e1ea20f6ca3b067229ac0f340b18162119c1a58a3d08be11bc51a82cb147e20340008a35147a28fc443854d079a28fc15187a9106e) (ReplayFast.packedGroup 6 0x106c29a85fd0d9e1ef43ea8db70bc5033e21086fd08fe033a16cc2430d821ee461c8a310d0632f4366867117b604ac5ec426b90ea214c6de854d178e2ec46ef84650d4221cc5208e1f0d9e108423489f7190e377c51f8e2f1c9e1e9c3d486ff0f2e185c33a86db0ed600ac20486cd09f632f4669841b0bfa1ef46db8dc51bae1bdc32d8e370c1a159c711856906a20c446e982731b8207a46d883451b52143420a8e471c7e0e341f0851284af28e45188853145e28cc0bc887514761ed421a8a6d044607cc51f8887086e032c11b82a50e321eac12b87a90f5628bc151889f112e221c51d82a5019612b451881790f6a153413d89f70d421e5c37f877502e2185c178816500560cec1a08701092e05a452080990dfa1a9c164806900d6047422b844d1036187a12bc2571482108437e87890b121f8c0b28dbd04d60b4c04c86a700d21c22135c2571c3e355c6658c390c66077c28c87bb1762090c36087b9192e147c101852910ea35b451d83430a5e18bc66b82450e3e35e46c786d10a66327c51f87ab10a628bc51c82a3113e225c0658a31146605e43da854d1bbe119421b88030d06334c20d85fd0f7a36dc29b86cf1b8a375c37b886110be09aa169ca3b054205a416382f084d70574015425790ea28ec1a18d6d1aae332c5d882430d821ee461c863303be1eec64b862f19ae091438f8d791b1e1b4464f8a3f110e1eac4298a2f14720a8c44f8897019628c451981790f6a153473c822303e6377c21b8701005605746de826b0dfa1e243948257123a27e441a83cf054e11d2135cd57187218cc0ef85190f76090c36087b9192e147c10185291ada28ec1a1852f0a66119429a83b71c5e393c70e86cf0ab215a4188827303d20d1428684151c8e38dc32d86f71bae37146db87bd0bfa106c66988030d05095e41982c9054e0f3a111ca37044623343298a34844728fc5188a331486088c01f85cb145e095c45f8a4110ba10841388305060e0b6212bca31148628cc11185cb145e28fc01f826b04ae28d2135ca3b0f3d095e5188a3f146e156c2b088a113ee10dc1e182710dfe0c1430b8675084200ac25f86d514822484397872505a5088e51b8a3f044628d4350810a844711946ab8ccb187218cc0ef85190f7607843dc8c970a3e080c2948a37193a32ac0f88cd7048a1c7c5d8824310061ec4669841b1abe35ec29581cb0da214cc5188a39146605e44298a2f050219ec64384fd146a11a428181ab04461ef46db8537189a10dc12b8853145e28e4066873f10e1095e12b826710ea28ec21a826a90eb28fc3cf467b9aae332c61c863303be14643dd81e10f72325c28f82030a5228dc64e8cab03e2335c122871f1762090c40187b119a6106c6af8d7b0a56072c3688533146628e451f8c4d148628c4232843701be12b43cf85fd0f7a36dc29b8a3504d728e44298a2f02f228ec3da83431ada2f1c5d88e791486327451b8ddf1aae17e46658e2f08ca393c2348871076a1c6c1308c8709fa140c0d588171b66371c6eb86f7053621cc5208e1f0cb638dc30685671c4615a41a883111ba609cc13581e917b62f641a2812b0a1a0e3433d4873947e1a842a689d507f217fc37f4871946e28fc350854d10a628bc4438c9d1bbe332c51c846501960a8c44b889f0f561bfc30b802b1b7a1c046e28e1f1bae1b3c37b885e90df0d2c23948698a6a37143678dd710cf1bdc3eace2f148238741db87d48bb315642ec439d873a13ea06ccddf117e387c4698e791486332c51c84651c9e037c256879f147635b41a18d790a5e363c36885330a6a1b3c08586a1146e327c34184fd19a6106c2fe87bd1b6e37146eb86f70cb6183471183511ba637046d88db31b52205c3b681ab01b2140c1d982fb0ce2144e1c185128217234437f40e790a6039c0854865990e1852430ca39147e221c3d583c3113a28ec44f88971bbe032c0668e791486332c7178e4f10be390448e8559106615a4188827303d20d1428684151c8e38dc32d8e1d1c3e1bf439483cf06960b2242fca3b110e39e452184651c9e321c27e885f0e031c044b6871d0dc5217e5208e1f08421bf432d87e30c1a388c1a88dd31b8236c46d98da9102e1db40d583e507c6140c36b816890bb28fc45083c290b71eac0674859884e10841f588bf1481215e4f3862c90a71c3451f45eb8da217ac37b484f837e29840de484d8e3616a2425c1e10f71211e36087b8908b36343de483d8e4e1a5241dc27f098120e64188cbc840b28cc62685f904091fa62fe87e8906f2f6c0938bd8871f00fc1c7842506091af635e8a3a8f6b03343da47db8502097a31ec1770f110f5631e83d48d632f6409487da826f0fa424381368d5f244c0a384da80b7172435886af00b515162a2816689db0d1c276816a8edf28e40f9876f02b61ca2418c469193d206640c81aa880f38fc720835f07ca0f8c203472981960334369813f0e5120be0928168870b0bec1d983848f6f00f43cd422b996632d411587b68ed324943b4891c862f0c5c3eb482d82ee07da2aac55507f920ae14381069053054c0884827806a0c2a412ccb3196a198c117822b08a1208e1a882930fbb38dc30685671c46387c1db87dc8d3b32cc65a822f04560a8234dc69b0d3a0f32410c2931c6d08860308220903f098412f481b87c20ba240cc7f30a05184e51c8179072e)) (q (ReplayFast.packedGroup 6 0x28e21b0c4751485061e0f98186858b227451d82ad114218dc19940e581ca0b1205fc017017d0d5e41e8a38868b0ea4416431d918a0f42007c0c3001d0c163868a3e85ab16fc51e4215884e0faa0a4c145029106160308214813f01b404f4115830a1ed201cc039022a07640298076835721940d54043901e010a163c57302e5093e1e58a40846728bc08a864c8447185c111405580aa049c1034223946e1584221410b858e1362021c73f0085033e38d826509bd010e5198a3b14da28c40218a35117e290421088cf11a2033c3d58951046628dc085803f087e0c1451f831b04221ea437f885d0ca20b14517857f0639042e5188043019e254446788d1119a290c51a870b117e234c08582230cfe137a119ca3511a228fc33686fe8087083402141e18c2e1e12073c17b02ee059206cc6150355016e10d821f02ba0b52021c0cf147e377c5188a3b00860e3c01f8343146610b421a8a6d1ada30e431981df0a321eec0f087b9192e147c6ab8e2f08ca10dc72787ab0cee0364021805b146903665208e1f084228d4643843f0fc60c143238345192208441c48e79145e2f1c22583c31b52068429088030a5213ec06c87a70f5228d43288a3113ee19b435486ff0f2e1d0441981450d361ad40bc881481b328dc64f8385050e1a0c27e865519b213fc04c8dbd048a106c12982a10e3e08cc2988497049e332202dca31147628cc53687ab0cee033c51f8a31007e28cc21b8853145e0364350805a81b328dc1438655013a00a435480d901ae039a1a2c0cf147e28c438888a10d520f0c13880d880b71aa402d4337827a0a8202dc05b12c10cae3898707066d094e3fe8e3e82c3124c39641418d9e375c3f0413d945e1b1c3d94043819e28fc42982a3008628d202dc7a90f4e1a2c34486ff0e82185c472802a8087227c44b87a90f4e221c51884370a9a1c2c324849b0ca2010c09782130a0a141c1b283f5130e016c3858887086e109c21088590dc6290432081b3065619b401583fd0282136a02dc13d0e02016c32081b3005219b441f88410d5d016e4b0870302c2054c4c0811113a6016c274413d8f521e9c328870b113e00ac12980290dfe1aa409e874110521c0a129c83f04a50c7604e865485b31404185410b821628fa135ccbd0f49095e41c868284a7210448e42379b7a3702111ca350e1615345208421147e083442988870f521bfc3d58a3b0cee126c32484f10ca200a40218137013a0c2c1cf831d0286043c36382a083ef10a420d41bd91420f0a0b9c487054e13ba098ca370c2e19d427540cf901e033a06fc4390e71036642c87ab060d033e0de8a31019e00fc51c8a33044609ec6ef8a3f02f2332c0f985cb04a628bc06f84ad11421af439f83c3085a09c43d58385060a0c34213842110b2254451a8a410f521e9c06c8e790e861d2206cca41068635b46ab8c390c66077c28c87bb02621b043dc8c970a3e080c294852f076e38745368a311c5e119421b8e4f190e32442258cd7048a1c7c6bc8d8f0da214cc0fb8a4113aa28bc450866d0ac21bfc24b86170cea17fc150802b078a05cc2c8881d01b212920fbcc9f194e32f4669841b0bfa1ef46db85370d9e15642b4831104e607a41a2850d082a391c71b865b0dee375c6de8dc4837b290c4f688cd0972271451a40d98d66139a067c26b019e28d446689ed138a26dc34386850f95033e1118a3304ae28c451a854d147205e446988bf148207dc21081f310a628bc51f888704f621d40858a3b02de29b421a87b5054a0b940b287e3019e06f45188a3b117e290421087e314da355c6658c390c66077c3dd8bb104861b043dc8c97190e32442258cd7048a1c7c51a85190a3e080c2948853178e28fc51c8179046e36f42c480d90e9a0b4a0dec3b5072a1c6c169859303aa050c02181bc819f15344438a3902f20e5c301861304ce010c067425784ae28d2135ca4313da233425c89c51469095e2a68e79044628e40f98d57199630e431981df0a321eec5d882430d821ee464b851f040614a44298bc7145e28fc4438a331bbe28c40bc84651c9e21d451d8d6d086a10b41a187b50a5e0d846ab8ccb187218cc0ef85190f762ec412186c10f72325c28f82030a5221d46b68a3b068614bc519842d086a29b473c8853178e28bc51c822304f6377c5188e2f08ca10dc72784ad04ae0ed438d82611b7a321c648844b19ae091438f8d791b1e1b44299853504d6327c65382d919a6106c2fe87bd1b6e37146eb86f705360f8c43a8a3b044628cc42982571b7a11946ab8ccb187218cc0ef85190f762ec412186c10f72325c28f82030a5235b41a1852f146228e40bc8c871922112c66b82450e3e35e46c786d10a6614d45178bc7086a10b425684371cf20ed438d826104d6327c65382d919a6106c2fe87bd1b6e37146eb8ddf0dee0a6c3da854d147e221c7178e4f076e15642b4831104e607a41a2850d082a391c71b865b052638741a88dd31b8236c46d483c3055a1d4c04d86fd03ee0b942108a2f02f21ed421a82a50b261d4c02187c501360c14249835708e90f8e5208e1f0cb638dc2b38569062209cc0f483450a1a10547238e3f1c820e341f183e507220d3c1ca882e86c30d841cb86030c26032c38d8267190e010c64887ab0896335c122871f1af2363c3688533019e290470e8873193e329c16c8cd31b7a) (q (ReplayFast.packedGroup 6 0x19243bb8a33084228ec517805f02860aca273c3e5068a28ca159c13d05a507de159810a83cb188464384fd048607942738a350f4a07dc36b8663000a078a346ca3f14860e7c348868f0dfd18de51f87f5147e0314517888708350f5e243828d058224a41eb455f94660a145184547989a28cc5d886270f590d5e16086a6833707240cd8200861b321c51a8ca709f6327c1ab880280071b5c00142f39c6e158c31b418985760c3205ec145017903260c482f30c0d000e2348663146e000c3b28168806706cc2a387fb0abe129a008c0c9006600420e7ca33039e29b40e8468b93220cc41c98a3a8cef290c24a8a43096607cc23c43dd8d1a1b12118c8c704610ec64c8876885d30ec400182408463270c2574095810a025426a41c387ba08c4174414383aa050c0e146478f1610dc0e64541850a28c2275ce1d1b8e14fc35884ea89ff36c46e3853f0d9e15643598540898727b427f8ad5098517ae0ae865888af0d4422b8dd481af035c5d845dd8d021c2c2c641d3850e017c0e945d58eee166a2a9ca31028607542a940a39486028c1f8450189be1384519827f00be08040bf8a30862f1b4c21c42eb83be18cc61c42138eee084a15fc2eb062d02ae05780aa84d30afc52042578a0228d2093c5d5024d07de0fb805d84d2095a008c01100b9155e1348676852b03d414a43f590120fd20e6c1cd14650bde17b8a2e898f1a6c519433193220cc20dec1bd147d0cd619a8a2e887317ac51c428585da0a12078c727087103be07880ee88e31fe4323434994860d2423844af9486131c57684ae8497092c51c4083869a020a083c27f020d0be635d8a3880630be4018453d8ff61a2a286c7fb0e2109061208dcc84b728e40f9825a89ff1bec5214009914e263c004443b8ba213fa196c43b06590c5e15a83170b150ce629e850c836f06dc518407580ea1772178c1750761061651d82f114da0ce2088c8571239037e08880df03090afe3e982bf02d109066e78381048105ae51783e702d6155c25146e382fa28c236ac05705b5127e5198281081d0ae620b8660816b28e4385865109bd02ae15c80ab0169092e24f8ad304951b4654381c88d9b057410046c9807e28c2361c067005e0dc2360ca3903f61b4c2ef4083810e020a35ecdc70a7e1b3c2ac856903d2036c20a86b39c8e38dc32d86f70d6308dc6ec43d394760ab41e98a6d05e11abe40488428047071c16d802302d11a9e1a087b689f3223427c40b7947602dc19d843e8cef095c3f346399baa0d421ffc6810c710c9e1ff832685ef0a1c0f642d9887e0b62032c0650ced0a0e17b82828d3707540ac81ce8baf18ac37f452780da05a2116c527148102ee03380ba844b270c2eb40bf817e08941168a4c8baf20242eb4695946605f421881cc8d271b0c2704331947610dc0ff832f153e0cc233dc38f1b8a375c29a86f7053636c46e08dd31045062e0b282e500bb062c02e4657947a195c1b54677947a01b432b864c8bfb10645198c4d18aa17f20f8cc910c5e32b40f8410f947e1e52028c675021e01ac028836a8ceb0124027836a8cab153444385968ca728ec3cf464d80da01941b5428f947e28f444387f50f0e20cc1e142578486106462a880519260a3c12b8a348c6f391c28bc4150a2d129e33f84a68a03103428040d9993e03622dbca2f013620aa2a9c84f146114362a984a683d7228428641e398be318451981eb03c5041e04e85b7020d0e7e521880907e107360ec8057039901e603f8079049d0d3e51782cd02d20254364408d811a0e7a103ca2f00be0d3c41d82068c0709fc301462386a614d230ac15d122d184e0be857703a50a0e018816484ef09dc141460d82ba00aa093ca2f027a049a0f1c1e302d1072e15683248283357c0e58d7b071e14ac6e283cb0a7e050224cca3f11421262301c15d040117f60f286191009117e3ba877303cd0a1620b828483cb13dc0f28384866b1c9c19a41ed945e044c22f40b7816602dc0f644e7990e32442738a348bef094426f45eb8e16137a2f1ccbd04890d5e0d08357178d0a7e48e8acb1231088e51b89f70445088614f8220852b03b43028294824f049c0b445c98f3e28fa2dfc8c50c2e246a2b3c31d0dfd156e573875e8a67363c1e545318ef211a451a45298f7e010a223c4471aad09ce51f87f504e5148651c81fd0196096226dc4db1bad146617788268a27357c283450d8ac22122283ca3b1ada0d0c40842738f7e010a0f4c27303d114163858702897307ec25c45038d622f6a280c7a5106207da25cc0c5097113fe3838596832f279c0cb44f18e4235e20fcc7bf0085020e0fc808289d71b3c43344e986a60e3c43444e789f6095a14ac6730b921ab209cc6050271098e131829489b711d46e2449d8da6127226cc71f0a6a35e43678d8f0bd61f5226bc6930fcd06be51a867d0e1606ba25cc26502f21f6a241c1a109e511d66c7838e88af36f42b5444d81361352221ca3902f2188a21cc6730e9d10a66e38dd6883728fc45083c281df03bc075854a87fb120c72143f593e212a21f5c60509ad0f963698305145d0f8e468867d0bed0a4629082908407080c14843d18a4214a2188c2030a5109ce188827284c70c4413143cb8da214ca1e2c6d11b6d0e3e3688db483bf077c3dd424599b209121c2cc6b0f710bfe3b782fe82e705cc52143658d2a) (ReplayFast.packedGroup 6 0x290411188530e1628cc450810f14621f5c00c8c87178a17e461c8c4d17b62ec412b804f10a636ac0878d571482088c2298e7914621f5c5198ddf0e1638740ec81d5048201ec0138e2f07da0edc7278dbd0281013e0e08071147a11241f48a310fae28dc519870b028a0aa409a84010b8202e4068809d008a013c05084a3014a01840a884970291034651b88d30ae2009c10d84270dc208bc0af864a8127190c351408f8f3e1bfc1698704809b28cc0248577039e28ec3cf404990a6023c024804d08920872024c04f00920c1451e867515360db2047c217043e1124032408b9466234c43a845b0d521bfc51d86eb02ba073c10b821d009a15da03dc85300f6013c3d7407b854228ec43a4019946228dc520836906e2019c0da804101a6034405c8577012207040a280710e66022c1f98093011e12542498151003201ec212841d149a089c0d8407b829202841714027861e009c03d41c5947a07140f384810d850bd615d87d6857f27cc395898f098908c624b816880f702442e080b9036a0da42248217043601ec29342298d9a1baa111c2311485069e21b854e833f13ac09dc5071b61014e2638e7910a636ac6ef8e1d0f3e36f451d8d6d06860bd46bc852f0482363c27440098e2a1eac004805314860e9c1d48a3f0da628bc42988a1021e04ec51a80470cbe202c2e486ff0d5203c4111800900a6290c11c824704a20e9c1d483df147e377c3698a2f178a214c450810f0d3e10642fe81df192e002c28f8a350f5228f4023865f0cde0f8c6d58d570a8e324c22583d11ada28ec1a1852f06a6327c34182450e3e35e46c7880d0eba12542498dbd0e160e2c2da83831cf2093464f819f190e13f20cfcdab071e37145198a3d034e38bc1d08e4f033e387c0c283db0e6a19c41c087a50a2619ea0cfc3bf14621cb40e041858a7e1b3c35e85d91b62196c28386f71abe375c3d2876505d1011e51e82c115521dfc023813f80820da209dca3f0f4e1ea43288a3480a700244698053008e01040658a3f145e20244508305078628f421e8645033d028e51a868301e2327a029c009147e20240298a3f101200244508499078609c41658611027605c41d480a28277002440487ab02760f940b28a3d0b0a28c2029ca2f019a15cc02983f082770e9c1f840538d221a3c37f400980121eaa019ca2f00a61e0a004c033147a00242438a43146a1a041cf8a3e801300245218a3f073e1a0451a4133947e1e52004ca3f001228ec3cf400990ea28fc3ca8009145e031406580cd006609441268247047204cc1288033001228bc51f80cb019a0934123813b0f5104ce51a870b147a0b0451f8a2f1466017c15f87770b2604cc0da8543045211cc23e83690d0227e41808303027e01440c283330eea10dc269822507aa247215fca33145e017c51e82c114621e742d4842102ca0a9c0ea830b0b160a8418a8050827f04fc0e54229947e0a9c3e4413f901a2024239413b947e09c451e82c11462108417e8a3108420b040b8813f027608b43378a35057e08a40b386a1146e18f451942fd82ca0a9c000847300ce0bf431d8225146908a6464815d07ae08a215fc9f913da11e2114c771122d00260198a3d04a2091c0048a43090e28fc2398047101a0d2c20d849904e21e9c3d48229057e05c40b3870f0a8628d215fc1650b0a28c2114c651146906fe2a185928013002451d879f147d067e1f48487095d04de1c4803f0ae9002651a8033147a199c160870b026e28fc00486a91462150c21080d50121002651f824d033e094451981b900122334340874f09121c8c1648881045106e620884310815067e33381b9037e00cc51e82c1033e0e2c164419f884e0c1c0cf8a30837f06e4126823f039e01bc09b870b084e00cc51e82c1056603540488543036a08e434085a9003a0c040df83e9090e0afa164ca3f101206f20dfca3d06d2204c1538a3f13da1bc20dcc4271466093411c8589084e0ef409b870b006628f416082b30d02093411c82c9147a0b042138487084606e40df83010d86204c4f689b68593109c1de8681057d0ace187838b056502462ea847a80ff024403f81ce857f27b43c840d587120352159c30b0eee10fc2ca4137946228d40878a3313da00cc51e88cd0d021cec1648427049a08fc16083dd057e0b04340838b056628fc3a785a10b5a04dc409865e857f0c3c19d83250b16019c15f831906590f76123824d0b9e173416489ed0e1600cc51e88cd0d021cec51982c10b02109c09d863d045a057451b8669127e0f722c0ca3f128a1d3c2d68581008e01041b488090cbd16060b285851012197a196c57705b50c96058873c85eb28cc0ec86d485930b2437a8a35147e190c32082f5056616042de86a8859309445188a3f001223342e985d105920a1451942c989121ea43d382fd146a1d3c2d6822910120c92159ca3f0c86190417a83250b46170c3544229911e21b41964137859227b435740a78a861c3a019ca3504a218dc1598a37048e1a344298a2f147e1c2c443854d0f8619cc32a80cb019a1fd438c853d006604dc3d486ff0dba05c436d88d1146211cc0b287410842029c34d869904511ace1d787408d371fd409b886f05a10ace1598a3089cf10443df840a85670934346823f0472214c15182ad0c6e139c51a8a3f101e1cfc51d8421056e1f8c443870b0caa))))) (q (q (q (ReplayFast.packedGroup 6 0x21d451d854081fb355c51f8e2f10121fd473c8dbd190e36ac51880fd14761e7a07ec41903be002c64a851f147e377c52083b7193e28dc70e8343050a393c3cf8d6d108e18bc1e8852f06a6200c07bcd6d0d0613f4122871f1af2363c1c78dc5030903562618a42804f35b43908d790a5618741a9838f1b8a14fc36785591bae1bdc32d8e371c8e1054190826309160a747218e331c460d446e980271b8100be51e802f110e28fa017c02f0fea28fa017c02f147a153451a402f81aa28f40048a41117e28cc0028251079e21544288a3f10a61cfc1e18a2f1476227c4198541018a1f0c37687070e2600bc4c482d681ab28f40048a4100a628fc3fa88870f1a275451a40d38d4a17aa068ca3f0012290451a85c5003e1bfa052c5c503661412051ca3f0a7a1bfa025c7a10095014e39f808b0012290445f805313da28fc40483ff1469014e51d83431aae002406882eb001635b42f8825101a628bc5e281a10bfa325c28f8a35147e377c4298dab00a603c464f862f07a214bc1a988031cf2355c05182450e3e35e46c7838f014a357c3d28c8709f9014e51f8a2f0c86014a069c009000a09441268247047e031406680d3146a0d244fc8a41147e28cc493860507c601b43858a4301ea03b43d387a910da1bfc32885430b8a129c154809d08e60a9c374862509c9034e0048a41147e28f444387f505461c643d48a3507c627542a686510dfe1d141cd406d8e1628fc45f87190f521bfc33786510a86129c1e1806d107e1852059c0b30dfd034651d800504a2157a05cc2b1021502ce32880a6815f37341bb8dce815301840ae8658814b393c3cf819e8143197c3eb408b947e1e5203dc49500e710d411a4071922e10dc22f406986760622029c8a10de61bd432086a30cde157438783290835012e21386c9060d00160028a34805f1c1c195802e8093132c56484ce805f04444b040279abe04ea002c0050cfe19f451f86fe803328cc0e78577009601a410f40059bbe28fc34f87ab0e16234c0048a4104a2093411f8223004e089473c8005055a2284575889d145e04cc51d8d6d018a03340658d5706860f64435801902ba01b437f81710da628cc01780a9015e017c6d5832f008500664358aeb0c561bfc2a185c306721f0c420883f00a5001651f80091482088c01382251cf200646ef869f0f561c2c4698251049a091c11f82a3021e28f46d58d5700e2234c52080a701e21e7c51d86ff0dd60f8c0ae83e7039e00145188a33014e088c04580490aed01c651780cd01960f643cf8a3b1ada0d0c038810f0f3e28ec1a18d6d1aae0a8c6d58a41044a39e46ef815d005d01c63158a33005e017c03986d3054e02a40578071127a18ac469802b0dfe23944708543097901c63d489610cde10dc198868b0cbe071c16d8391038a28c2036c5430b860ce43e18841107e16440d3891c80a7164448b402f9c9e10640ef800b148228cc2fe81cf192e147c518880303b20754649824108960f442978353005e17142b3402f9c3a327c3418dbd048a1362013ca3f0de600640048a410d3e1eac3858e1d049a08fc1db82251cf2009c51f8641005e28fc32186410cde21d451d8a33114228bc02f82ad026628c400c80091482088c3d5824d048e08fc11c8497027a0a8416283d3086a02bc369807100e607042bb80b303f21f5c51e8383070e1cb435484930b8a18042e1402f946e171437f4027804e1d1c72740278832077c2fe8c971006324c22586430c8219bc43a8a3b0266355c5198a311bbe0a8c35183c3147a36ac2e280a704e2161c51b8c9f145e2f1c5d8805f1c5e125c0178bd90d7e03dc0138126809f029c351402785420bd200cc70b147e006451780c50caa36ac34f841903be002c5e38bdb176217f464b851f004e18bc0878d5707a200245208223019a032c1ec879f14760d0c6b6852f06a6327c1db8e4f044a39e47178ddf1c3a28cc62687ad0d06091438f8d791b1e0e3c35e8db10a0e357c518869f17b603145d885fd146631343d686830bf230e4026cc8704ad00be6b68a3b068610640ef800b0bfa325c28f83d10a5e0d4c5188c39100628cc62685f90d06091438f8d791b1e0e3c35e8db10a0e357c6438256804f00245208a3f0b8a1bfc00fc6410639006651f80a7003203c400ec6410125006651f8853014e002452082230f560934123823f1462006406680cb01fe03f4081801d02ba01cc36980010366175a00eca37092e28cc0e88217043e0764224845b00ca023a00cca3f1142043c6ab869f0832077c2fe8c970c5e327c4018683048a1c7c518800b0a3e0f4451b80a70012290411187ab0e16234c128824d048e08fc00c8a3f1462214c51e80a70012290411188d3049a091c11f82bb011601340ae801d0bfe1bfa00ec0a70eb61bfa00cc0190716197c2e482c9101a28ec35486ff0dd60574026833b05660fb410a8e4f00a5006651f810f014e002452082230f56234c126823f00321aa437f81710dd61b2c0ae801f003a080410a8306803328c43d58a3f021e1f5c6ab869f0832077c2fe8c970c5e327c4018683048a1c7c005851f07a228cc4298a3d014e002452082230e1609441268247047e08e400c8449004e16ac06a80d3084e0dbc01783e911a60024520814500e213341ef800103661bfc4b0890b0dd500be0e081d5005e01ec036821a804f) (ReplayFast.packedGroup 6 0xd140308275087203ec320866f084a21d41a682a714760b942c2824d0716106c0df442580c229040828a3d08420a3411082750872190407d866f04fe121c16084ef13da23341708a2f00c607641f281d10ece28ea0dfc6a901f206fa170c64101f619bc2dc85b3014e0b840d94063948228f424382c100c216ec07c836b00c6019c04c806b08aa197a13ac3450842121c160827f000a07cc07a825f04c206740d682db04ea21d41a6834b031628ea13ac47d04ea125442d442389e20f7a20ecdcd06fe373a17ccd5f063104162118a3b083a2904051c72701f228bc3858a3f110e041405182a50c820be2211c79f147d107651f80fd910e03dc385885301be03e40a980fc8823104425b843912ad106630189128823163c51f895708320eb41d580610f3e28ec2188603082210e431580051462062c0b786fe88331e7c51d82851461104652081b9147628fc3cf43d78fee0f5a1f9c7f7073908361bd81e282c7045c1f940df947e1fd410683050546058c06f4213978e16ec5e240f981f2084a18cc2fd06310f762ac83dc881b321c3f9411b9b5613fa082c8870e16046c32440f7822e041407b4405807e1ddc3e04213820a084a200c3a904590ffe3bb836a87e704142cd422182fe08821b8ca3d0582121c1b8422182f210e2109c22104250fc646286ea86d328f4160848706d10fa66658005199107965e380a5190e32446538a35145e07941358837104901f60f9807c87cb1f8c3d5411b823603f21efc34308e90f7632e851687af329c1bb41c58dee07121eacd611ada183c6ba8db1062a371c29f844f08ca375a1e9ccc9146628c42fc884b0fee0c341bb43cb901a28fa1b5c3710c9e0dac0da838b0e16164a03bca310826154a02bc1d900ae01da17cc2f90012081a179cd5f05e503de38580f683730e840dc43c582ce06cc3a042979ac20a5a1dec98f0bc10e8e39b834314750e6e299839b06050c6623a831907371adc6ba4359945e026c02f82cd01820d621c7c01102c90a2e19d828a870f187c18542bd86760af418543858f521acc37f411f84a6047c1c641a183420e14626818483f307e45194377990e28d43ac82f108d2327c3f9436f8926125430f436d9b8a14fc36786b11b821af437b8e3f1c820a4c49c835105d2374a1a4ca3300be0a040e34339945e2f1431384f48667201430c80a485270a4c3ee43318fe6186412b432f89e2186a196c2ef0c5d0cae0c287f280c71db404680628653329c2f140a5814a0e14626848285ab0b5451e423984861fdc11c8c3685ab1d5c4ea855b05a9070628d81c084070b8c177851f0266080a192c2e305de147c3178202811f1eac047419b833628ca114c8c5045100b614f802c863336441c743159b220f12181cd9107950c066c783c483131c840c442fd8e4235ea17ac71f03110bce38f8d7a848b32fc12242f1997e1f9a175c2eb192d002e175800a83bf077c64a42ef83be325a171c1df00150ac631084fa84af188427e42438c42324a0d0c24309ed02b61218418814b068427b405d8ce60292026c05d009902ae05680aa83df00340f741b985da06e210bc05d04ad03461ec80d082ab20040aa4199842e28ca0a6c14d14710046177801081eb0e1c0cc40ed81da03d2154c29d1aae28fc3ca41c18a3e0702101c807040507060e08202853f068420c429d987218cc0ef800b190e325428f83d103e2212a099ca37193a11a40994295811203ca145c2bd087d050e210814281a3290c46983a301a2290213cc71b04ca137a0bbc17702b6074206cc40d01b1072604a8168834f07fc21b8a3303922a1c0d3407385160e4c039419b828a1d042688a3702ba0a1c0cd40d98a620362126c2c10cd5091e517805f0b6d08fe35f883708a21022062ca2f018a09f40f642398bf228ca11ac313108a1adc28e422f86e605a2113c201020a128a0c5c165006a062a0c1c921030508761bc83730e59086e17681910371085e02f83228403182c2cc40f581ea18920f7c1ef089907e6368820083cf35b451d83430a5d071632d82f2838307c44034053946605e402941bb84f2207a0d8c053146500be0178a3083470bc4120419f884228c20ccc267095a10940cc41898a5614b435b8d78830b090c279415f8e1615344ea829482a331544024049809229020a6c1f3088505264f687f9136d050625d8a4082772904302814d0dbe1b6431684cc826b0b9432f8584826732ac6604111947e0f0c40586fe82171eac3c0404b92de012a081c3d9050903fe15a85aa81fb221c07bc54d0b3903464f78404811728fc44387a903460f0a036c591053d014e0ac81d5039d012e3648427009500be01e81d903750016045823f048e09341288009000a014c068802f147e1a7c43a8a3b068635b420c81df0016355c6ef8a41076e38bc64f8a371c3a03fc72785fd192e18bc28f83d10a5e03f473c834913f236f408180c510061a0c51a8c87048a1c7c6bc8d8f079603dc6d581af00d9040e07e800901161a7c43a8d5701fe393c6ef8a41076e38bc51788531b56040a036c88700da0314151854d110e225c44f8700820735b451d83430832077c00585fd192e147c068862f07a214bc1a98a3704a236f473c8c9f00a6002470e8803190e03da07ec2510012001402980d11466022c34f80fd148222fc4f683ff146903fe12880051466)) (q (ReplayFast.packedGroup 6 0x371429f8a3d090e0b0413f8a3700c2125c717834508421e0409b82411762375c37b829b05260d446e98dc11b621f641e9804d04a212b42598bdb17b2189c0128607145e03e4153812902560dac1bc86aa806b00d43cf8a3e806b28fc01a8a3d01f900d601a80fd147d00d651f8e2f1ada31340058213053e315419982eb0a3e355c19683d114760d0c2978dab06a629041608e1f146e009c2088e4f1b7a09fc0308a310bf208842108345092e018c233834d054e377c73c83e505ca00d42c286070482321c15e80d7000a199429a802509ea0f4c4038c390d9e0364197406384fe28c451b8061004e088424b85f91ada31340058213053e315419982eb0a3e355c19683d114760d0c2978dab06a610447278dbd0e1630e424187f700de1d8423a8dc50a7e028413f8a3700c2125c70f8ddf0d9e1eac2dd80f9148210842438e1f0e1604dc3c081170482021c231880900c5021e2038dd7010d028651785a70f56189c5208421090e0b0470f8dbd026e2ec40488ddf009a06d43ec843d1b620b2473c836c810f39e40e240758aa210f2013c027147d01be64f8ca7081a091201bc9c307e9009e01380370b8a007c37f4037806e1e7a033c2c1090e019a01bc27f146228dc0308221092e01bc01b8c4d0016084c14f8c5506660bac28f8d57065a0f4401384111c9e1c2c51d8d6d068614bc71783b7044a39e461c8483010e0f2c22d834d069603f46d5835300ea09fc03082c108420d142b982e5049a161428c838b0cbe0a840de82ad027a03e42ca40759c3a01d43798cc907a6201c3ec84f107be037a03ac439000a062c0b88075013a170c37f40878822393c51d8e2f004e0edc1128e790426313414f8c55066630e424180870de60f4c3ec8d6d00160bac28f8d57065a0f441a1852f1992201c2788d5f07360c046de8dc50a7e028470e80df9bbe03f408d40a180c209fc0138a3700de28c411082251cf2125c2088e4f1b7a0b0421080fd07ca36ac1208db11bae37046e98299053608f46ef8350810f327c51885f90426313414f8c550666018413f8027146e088451d8c3909061fdc65382251cf20edc6b6800b05d6147c6ab832d07a20d0c29784970822393c64387f3048a1d840438a31087228dc38587c7044209fc002825f04c201bc07a8061004e00dc11284970582121c21080fd077e1d742b7849509261aac1c1822f06e101be013870b147a15344ea87f5110e11bc07b854b0c0a1ab40a780de806f1e7c626800b04260a7c62a833305d6147c6ab832d07a228dc01384111c9e09fc0308a3b1ada0d0c2978037069a0d2c6ef806f006e0d2c1a683cb147628dc385806114621084110834502ca0b9412685850c0e0e2c002841b037e10e2037ce1d146238bc1db82251cf230e407e84831b560d4c03786f319920f4c40384f107be0282037c2210e1610e43e380050792062c2bc806f033a0742050c7d9023500de6b68c4d0016084c14f8c5506660bac28f8d57065a0f4451d83430a5e327c51b80270822393c13f8037146217e411081b1076e089473c8c871922329c61c84830fe609143b080879c5e387451d83431b7a377c07e8dab06a611d46e2811b0a7e1f64367826b0faa17c437b82e91bad00de51b8487044a13ba013ca3f0f3e290416e83a9146202842e28727145e041451e870b147609d405085c50d52377c5208105147a121c16080a10e4e0184385827f082228bc2e28a3104420b7451d80f906d631340058213053e315419982eb0a3e355c2fc8c3909061fdc22583d113ee38bc1d483a708d2387c7278439062e0454043818b03f6321c08b809503760e742f1802707160d742c981ef0df20e1437f809d0d2e04c2013ca3d01ea28ec2fc8a2f058236ac6ab8dbd0d4e0da40d18253036a00dc013859b0bde0d54135812b07261fcc3558c9d06f208c216ec105146202840b14275854e045435a4163947a2904210828d028a17143548384814328fc5208275075231340058213053e315419982eb0a3e355c19683d1193e28dc0828a3d058236ac70f84111c9e36f413f8061146217e42108221092e028443a846b069a0a9c51d8d6d1cf2377c1728035049a0d0c1f28607057a2ec4297824107d200941a985351872201c2ab86cf03561d8430d40a184fe28c451b80610442125c626800b04260a7c62a833305d6147c6ab832d07a204146d584111c9e02843798cc91872201c24182f506a60f4c6af831902c602843798c4d042630e42418a3714620a7c62a833307a60cb4664880701f619041108a4104ea234c0828a3d090e0b0470f84111c9e09fc22e846d13da0b8407c836b05ba2274193820a85bb09fc51b8061092e10847178c4d0016084c14f8c5506660bac28f8d57065a0f4451e8487058236ac6de8a3b07ca09046ef80271c7e094c04f86750431058e73c88751b7a38bc6d58e1f0fb236c46ef836c814309fc5188a3700c2088424b8a4104ea041451e848705821c2c21c87c70f3e001407a825f147609841c783a70752062c2108a3d090e0b04030880908ba0f9405085b90b660b7432f837100ce058a050ca3706c616dc15082ad0f5602821c7c75d09261254355838306e21a9c117c067045d058e1bd8168810f0ea41d3838f147a0e240438368822f045c0b18595036a10f213aca37146228fc3858a41020a28f4210828d0442) (q (ReplayFast.packedGroup 6 0xbc1528053018a08cc2db81070052023a01dc03f01be0e2401d811301121c2c01780f281030a1c06f803b010207b201dc03f071201a404188bf001e017c143857702ee024c0b2804b00760abc4b08159034d024e04184a0810f28fc00f85c50dfd0206385802e804728fc0128a4302f628c40118a37003e024c043819502fa0bb431a82b501020282043ca3d0cda1bfa040c4b70971008e0bd809300be28fc0128a431462105c01f817d08620a1c01184b10956021c51e89d512ae02dc38d8ad309ba020431f8229028a026c05840b7947e00945218a310126061c51f84df0cfa19fc37f40b1947e0a1c02f8195082e00fc0be82ed08621cfc05b8577059a0d6404c8109054a251c0a084408137143437f4087850e017c0ca803f05da10c41c4863500d20ae407f82b5067e0cf40ad80870c261cb4044837d017d008e5188093147e0094521818702f603440418a3d028e28fc0498025148628c40bd80d10136030417b828700be105c0be82ed0862008c1f780b6812728bc0498a3f004a290c05884b70e16060a058c70b12ae28fc0128a43146205f405884df0cfa19fc37f4093812628da0c1ca3f12ae137c33e867f0dfd05ee51f865282830b0c2bd8140814327dc339870b08720d9432985c50c52253c0d9843100be1dc420c4093947e1c9c07885c50142024a095ca3108420af4095416d880229020b1ca37193a11a4194414f989a08140d58cb3196a03b429d86e5074502ce3d380b2828f143408086fe8287221c3244073892a01ca064c10303c9016602c80c8826f1e7c10d8a3a82571d8c0b4411b978e31342414087886205f4043815b03a503fe0418389059e03fc0b2411798722f1c0528c87192233241868758821729044ea877b0b221552082c75507f500ce019816881c728c4210828b0aa600fc07d82a10bea038c2cf410397b617945ec4039868200e2080c67d0c8210e2072cd6b147613c407240fd839a10dc10a848d021503ee150805702d103e66d584da81ef099401f814281db32d40768cb281cb11d422382f881bf290c3408222801f05ec00740d79312259c0c140d1832a040a05cc03f07120b0409b8a9f0f3502c613d8265000a07cc12f40ab873a0dda051c3490391025e11a8db08017009c005408781060a0a042cc9f07ad01be3b98991123a051c10540618742139a01ac29f065a01ac2fc8a308017002c51f8a430d020e7a005c00b006a1cfc51d40258d020892005c00b147e1e7a005c02500161c2c05084e1049619fc07d86a2804b009451d84b7000a28f40058061014202140128a3b00c201ba042ca370ce6141451880fb0abe0324068816f0d4501be00284b703e6064413d825f05da10c419181c7031a28c414280c9034a0f6415382b90542021404b84d4804b28fc0378a3f004a1e7a037ca430d020e7a035c7f700dd009651d800b147e028401a80a30e16002c05080b114760d0c6b68d5700c228f46d58087146239e40358a411c3a00940058a3f01421bfa051ca370b8a1bfa01ac00b147e0284385885301161c6415681010dfe194407284e1013a00143a940258bf236f451f8e4f1bbe19fc2a185c5101616f4282857d178e009461c884b053e3134177832d05c6120c28f83d10fee14bc03783530ec214d423a86cf1b8a00d2035ca3d0e16002c05080b1147601841a2806b0e160d341a582a705ca039c0b68607000a1c64051406b947a0b042438421068a28ec51f800b0e16018405c816f0cfe150c40582e509c215f405385c3026e001402980f9013a181c0c5859306d60d9c2b98583071601ac05540b9801628fc05086fe816309ec2c6824b0cfe03ec35140a38ca21382050c67d0c821412043ca3d147e002c38580610bba1a041128809119a14142708a41074a064c0028a31033e0d14160849707ca021c0b785150b86062c17280f9013a02c41d380b906ce1e641b540878c8228fc37f400b801619fc33e8a3f0dfd018e18983148017009c005402f800a137a013ca3f0f29002e005839f147d002e43a8a3f00161714013801f0dfd009e51f8a310016171451d86a91482002c0518a3d0582108401382210e4e28bc13f870b00c217dc21c8249095a12cc08a80630142009c51f843904921c2c2fb800b0e4e28bc5208421014628f4160811500c6058c2b9809511a6121c2e2815d00f200bc21b802b0f560e143c08086805f009c52084210016028c51e82c10e4e28bc21c811500c612cc25682490e1617dc110827f00c2103c01782da814307440ea81d9005d021e0a2826880c729042438461045a0a9a017ca41147a121c1608421147e28bc0b18573012a0a840b487ab0cc208741ff400b801600ba01ac17f076e009471783dc805f28fc3cf4025892e22fc6e68dcf07020ba4120837b0aee249c323860d03a1002e51d83431ada31340058213053e315419982eb0a3e355c19683d10a5e28c42fc8c3909061fdc03787610a66018413f8a371c5e00d41db80251c3a009c2088e4f1b7a28fc6ef80fd044a08846d58e79092e11d41b68dc51b6214fc3ec86cf07a61564379823b0a2e391c71b865b0dee375c12081cd10b200ba012c027146200d42088e4f147e377c07e8225044239e43d58a3b068635b46ab8213053e313462a8333065a28c42fc8c3909061fdc03787611b5611d400582eb0a3e0f4429785331b7a) (ReplayFast.packedGroup 6 0x223c4b684c8820329041608487084205b408a82a681ef19fc35140f3947e1e52078ca3d13aa1ffc3a840e7910e28d42a683f90caa1f0c09c40e39aae1fb206eca3f0f3d03361c88180805b00b45194059819a016206ac69d0456209415d85cf0565033e51b8c9d08d21212064ca2f1152173428740c39466313406140c785f60ecc05b40c5840216942d784be80fb31345198a2f0c4e01f2061c5f9065502f65e38c9f1762061464387f3146e032410b40b984021ddc1af84070a9207644268596815710b40e940a594662ec40568c4d002e01dc5178627178a08e4653826b190e01f2050c1b301e102262b68456810708dc079407d97622f1403b833080af20244f881ea807b01f41298341007a015a03ece3f1c820f6c12983e1024601f201fc0a519222ec4653875905e203b401f408183be036a02ac08100aa05a2040ca2f0242043203ec125149901de5d8833880d328fc3fa88870785012641b8103034500fe20482568013002401c8a3e800737346e7838106f6218c0f180028073290c40488cd01a9000e00188188063228439840198e5e229c1de401782ce0682006ce4f0829002600b83050032002451c8a3f009229046de8a311c3a003408787a70f5200e43cf8ddf03e6176c72783b70b962f142fc8ccb007e36ac0878d57053a00641a18009147228fc6de8a310092290470e800d0f3e35b429783531bbe07cc2ed8e4f076e172c5e285f9199600dc61c829f014a0bbc3cf8dab1c5e31342418c870fee07c4018403f98720a7c052832d100e36ac6ab829d068635b42978353189a120c0428e2f007d00c60558807007d00360248a31147a00640048a39001a01a425b82850062031c1ec4069946e002451f8a31021e1e7c7278ddf1b56332c2e58bc5053e17e4626815104060bbc09988071aae0bd41a98049148200dc1db8e1d1b7a30e424187f709ae38bc01f404b9c8e0f02024ca31003228f405c810e807f355c17c814080731d0c1124031948222fc1c48009147200640068265029a28dc00b856102f2172c51f88a108560b7c12a81f5056a012c2528a41146e27dc2b0834709da16443b5804902ae1d2a00dc7d103460ff200cca3b147e1e7a00bc009145e172c518401585420dbc03e400f86e60de45264009820228fc00488a10fea221c1e14009945e00240808a3f003229040bb800f050e1cfc51d86e300be01dc518841300621e54176803f01c60a2c089809906b204242bd84410549003e0048019148228fc0808a37146205f433686730f4e1ea44ab80b1019e02f2004c101060a28fc0808019148228bc01c8017003601a402f800905ee031404c828706b2030c3e6880f054a1eac3d387a9042219445188421007e0c1c18482b706360594073815b0f461c6c28040099bbe01a401c86d7178e0a7c727810108ca006470f8a41193a28c42fc8471101e355c05c82a9068636a4007800907d21cfc0418d6d1872045c177852f0236020464387d91abe04cc1a987f302c636c417e8779011210a440b83d50dee15b407b400f946228fc0808a2f00d2203c01f8019148210840078a370cda12d433980390226006c00b80150f561e9c3d486ff0d5202c40b88145036e1c6c136826f02f6081c1a783930ae6059415b80dd070d01a651f879f147500e65e3829f145e28fc727810108ca006470f8a41146211c40bf8dbd1bbe203c6ab80b9055210841a180391b52094c3d5879f051635b40b4852f01420d4c66485350d9e060c51f8101012601a20c1ce2f0ab203440f480bf082a391c3be86f70bd211d43b08807065a029461c417f8e7e28ea0bdc27f050213020a0c7d9028105de5218681073d040600c8a41147a28c40808027017104063298a3e81ef18c471180f7083e105405f810103d1059e30c8150828f02fc0f441419b6203946e086cf01e60502016c0a50c3200b20a0c5590dee1f7a080c32101ff38bc2b240fd9c4603da07dc65b0ac503de32d8e3881e7371c6ec40e59b8a14e206fcdc51bb1036e171851e81a339e42b440c19cf2144205fce7901b5028e06580a2816f1aac51940b58d2a03f2059c67d045102c61d783c4814305e407b406780ce28f203dc28900f500de33c803680fb01f451b409b819607ba049c1011471004604382b0801b0034008408988460392043c1a10485020e4028c4d18a902063fb8c4d090500b6016880480d319b437f403b86a614da014c27f04f6092a00cc0270031008e3c981668033021c51b8a3f003219043218029004600ec28686a2807728bc143805f0d5219fc104809d0f9a0ab404540238032190c51f864100461a8c33f80a6804728fc0118087003228c40bf8029147a009473c83b71c5e36ac61c863310960bbc31785f9189a28dc7278a2f178e0a1c24181b100d6355c14e82f506a6313461c8bc7090628bc51880b91c3a0e241a1803f1bbe28fc3d5879f00d235b4166876101f611d406286bd07a61fa2014c875147500660148a2f10a600a45178a3f00461e9c3d48651146209e401f8087146e15fc3cf8a3b0f56037c51e838900d222fc38580b3016a088401787c70c56014c07e815d02d2006414a40298046021c51b8a3f0f3e28ec51887a70f5219443d580cf005200ec4298a3c805328fc0438a3700461e7c51d8a31001e017c14387a70f5219443d58081147a1c2c44384390a0a)))) (q (q (ReplayFast.packedGroup 6 0x8651b84871b7a377c518834508420b045d880ad187206841928d57065a201c17a85f9068628bc0d48853010a00841c18271037a0f2c3ae84d309de124c24a836f074e1cb4526838d0a32059421680450082111432b83bb0772387c2b78163013e016c6b64047947e20242108039008628bc450851502fa197c16586a30f561a140238575044a06b4146406999962ec40568c3903420c946ab832d100e0bd45198a310bf203ec1a18a411c3a0edc43a8d6d021a38bc0348ddf189a02f46de816280d328e40218a33147e00e407d8a31146e21d40868e2f19962ec40568c3903420cb44038d571ada1d8452083b71c3a0c9417a8c9f190e171c0bc825b01ea0d0c450813900e6377c03481111b5617ec23a875901da02ac01d86cf01a21bdc6de85e8827328fc4508a3301f628c443a810d1c5e332c5d880ad1872068419688071aae35b43b08a41076e387419282f50bf20d0c0d480850bf604460318ddf00d236ac0ad410d948228fc11286850d0e1bfa057c14f021a1de2055c0af083a0ba43968a4d02b202aa07dca3f14761e7a010c48701f60084153813f016103ee023858502e503465208e1d076e03ec3be80d102a202fc0f4410984e20442024cc9f17621fac0418dc10dee0a6c071817b0c62205c6e68dcf07020124084411780c603940a386cf1b5615642328156821308340d540ff835a093a07ec63101c705dc07140e7852e025a071ce1f0019037612382ad078501ee52088bf0215010e5d880ad189a005c17780db146636a451e8ccb147228c461c85f9030a045c403829101fa290c02184b3095a377c6de846510ea0c1451d8d6d03ce28bc5e3862301ba321c1f9837709e20f7c2f486f7053638bc51e84651b522ec40c28017015a0bbc2fc8117100e13c41ef85e90dee0d0c03d8e1f001a1df431885651b8203443f581e90fde02fc0a880d90d7e00f206eca3301fa28f46d484651b7a31345d88c39030a005c05682ef146217e408b80db1996201c148887503ce188c51d83431ada377c5208e1d076e0b543678d570ec211d42f486f701f603440f480bf02a238bc3be407b947a11946d482d501c605da021c0fd147e28f406e88d311a222fc52080430b8a1bfa021ca31148628cc51c8179110e28dc13d81f3029a096c1a287f508fe099c07383c310a60ab4517807b0a420bfc30f82e5056e010c16240e794761e7a06ec0fd148631345d88c39030a005c05682ef146628c42fc811701b6332c4038291147228fc51e8da91bbe03fc5178281190e0fcc1bb8189021204e451b8c9d08d2030c3bc814102920d0c02f811508ea36f423281230bd21bdc14d80dd03f60adc13981f902ba059c4fb8a3d0fea221c2a689d501ce0f3c14786090e3a1c5c42a83c311da0b5c4c4891e82cf05fc3188dc10fd60a5c3f78d570f1e35b206ecda9199631345d88c39030a005c05682ef146628c42fc8117100e03f451c817901fe28bc64383f306ee04e464e80c3146e11a43bc814102920d0c23a80db0522062451e8a3f1b7a048c23285e91bbe1bdc14d87f5072e1c6c06e8d6d0fde1fac6e0863101ce05fa0a4ca3f14761e7a09cc109146628e407f8a2f050228c407e8a430a4205e451e8a3f110e05341a282ff0e360adc32a87f507860ab406e8a3b0362017c172813d008607341694109989a2ec461c8185002e02b41778a33146217e408b80db1996201c14880fd148628e464383f306ee06246ef8a3d1b52290409c8469029207cc64e80c30ef205040c1834308ea36f42328109024635b471781668307042451d4149948228f451f8a31146628e40bc80ff145e04e41cb871b0fea039a09cca3d148227546268bb11872061400b80ad05de28cc51885f9022e036c6658807052203f45218c8707e60ddc0c48ddf147e221c2a68da9146e327c0a680c30e361f0c0a483431c5e36f423287f508de037431186630271052651d879e827335b43bc816681ff214c51e40e7947a221c2a689d5079e0aac07340fd947a037e4e288cd02921a1434387ca807f2ec405681a105de036c6ab83111ada14bc0918c8709c600fc20485fb04ae1fac3bc8dc1102e037c2b586f70c7204e2006c0fd01fe034400681e882ff387c0bf4181910e28fa0bfc0fd01fe0344131800d817e003471785f282fb2714466851502921a1437f41638ec217ec03180e502b61b3c6d5855908ca058a099c6f701121df42f98e430265056e3f581250106056a099c565001a04ca0a3c0630fd604940418146820727440814139853605da099c139026607a2092cdbd0249056e367855902b5059e0a084750bd21bdc14d87ef0fd6370431888210aca03440b38262828f1b3c37b814682f71bdc04481779042159406881e902cf02fc1db815082af17a406886f702ae07a20a3c77d01f603040a8814682c717a40adc0d10dee098c0abc77d02a202fa003c21701b235840034017815a005c519400d9c920032060ce4701810546723800c8283358417e41399c9e1fc2068ce4f01a104ce727850a81cb14cc072412586060392091c35301c904862998534823714cc29b4087810e112a08bc7f70895044e1898db2817302e4518405580aa28ba058c2c7148500d6016803481371a240584031806228ba009c013013500460168c4d09ea08e4519839d0c320042086c0ed047d042651f879e8207) (ReplayFast.packedGroup 6 0x28fc51d879e802b28dc048830f0d8e04a400a4003800228fc3858a3d05aa15343cf8143110e1fd432a89d5147604bc01f82d1145e057c51882a5146e28cc02f82870f5628f452089d50a9a1c2c24d87c305a2083c09e800302ea0a8421382d8807f28f40238ae7147a29044ea88bf057e1534385849b0f8616d421d803f07ce174c08585910276065c3164047948222fc15f8a3d0a9a1c2c24d87c30b6a10ec1e785d3021621543164043990e020201fca3d13aa0412001ca3d148201ec4ea80ee800328fc3d38a3f0072010c0018047007e00042e28a41058228c4243842102da28e45198281086e07fc0bc82db132228ec0808115093e2bcc3d587950f521bfc4a587cf03360a341d3857303f61b4c04a83b5034a04aa023ca3f0f4e28c451f80010b8a011c46886fe808f010c01f8a41058228fc01c8421146628e400180010b8a011c08a8101147205e4520803913ee1eac3ca86ff00d21e0430b81fd01960254095802b04ba1f4c07f404794761e7a01fca31147e1e9c51f80010b8a011c0018a39000228fc2e2805700e6016c08a83431c5e1e546ab8ccb176202b4626801705de321c0f8880708d228cc2fc8c39030a0fcc3ac82f30072377c54984210086121c0bc803713ee1eac3cf87a90dfe01a43c08d6d0f9e1e5c30b85bf069a032c04a85fb0ed623ac292812b00c606d42a68777087a004c6d580c51b7a32745e3803e80e7010c02b8a3f0002000c51c8a33050200e42e289f70a42016c08a80698ae61eac3d486ff0f2e05c43ba82a70ddd016e51d879e80af38746658bb1015a313400b82ef190e07c440381c1000211a451985f9147e30e40c283f30eb2062402b8e2f1bbe0d0c01b88bf076e1e546ab82f300b607846b685fb1b7a045a02dc001147e171437f4047808e1bfa02bca3f14761e7a001cdbd008601a451f8a3100b6387c5178627178a2ec4056802d05de30e404380db1996201c14880011472015c039834310ea35b40f38e2f146631340bc85f90aae13c46ef810f10a6355c6d585fb0006051c07585cd080e02e4138835680eb22841a683cb054e043c09a407394761e7a02bc2c10072121c210816d147203d45178561114205543ca880900ae0c7c32f8a3b146605e43d5858508ee0c3c153833d067e0dc4033837f054215dc13b8079039d016e51f8001006e28c45178627178a2ec4056802d05de30e404380db1996201c1488dbd00b60d0c5198c4d0bf2155c0c488751ada377c08788531aae36ac17c85fb0fd6048c04186f7053638bc0bd8817190e0362034ca3f0002290401b83b71c3a28bc3138bc5176202b401682ef1872021c06d8ccb100e0a445188dbd146631342fc85570312016c1a18ddf021e355c179879f1ada17ec717811680b728ec3cf404792960c72022c0750401010651785cf0a12123a000c0f3000100f63d582d8804336ac6de800388ea039436787eb028e020c6e080470e6900060218021058228e451f80390002377c25684b301f60d0c6ab8a37146609ec6658bb1015a28c461c85f902f206841968325100e0bd4022805f008238bc6268185010a0bcc01e8ccb176202b461c81a1065a201c6ab8a33146217e46268185010a0bcc07d8a39146e09ec0298043147e00e40108045008238bc02f832505ea05e424382c10002377c25684b30686327c6de879f1ada17ec03180e5000636ac23287f510a614a42f48bc7081e07e416d86f702ba076c0ee829b01c618c46e081130a7606ac35f823f0a0605a4493849306f2070c1f540038bf61fac0418dc10dee0a6c071817b0c6214ec6438002807b387c01e8d570bf635b443a403d80b636ac3fa8529081e0b6c6de81d703b6045c1c6811f007a03841c183750199016e7178dbd068611d407286cf0fd6051c0418dc1007a011e37b838101f9010651b8a3f007200845198a31068a010c51c80fb008a04541538ccb176202b461c81a1064a355c196880705ea10842fc8487058200046ef84ad09660d0c0f98c9f08c6116443a80411ada2f1c06f87611b5611d46de804701ca387c04686cf190e016c01e8c4d018602f471785fb0fd6020c09980af0a75016e51b80990c9a0862023ca3f044a1a1434386fe808b332c5d880ad187206841928d57065a201c17a80211462108451985f9147e00e40218487058200046ef8c9f145e2f140d4862710a602146d582f305f2010471780451c3e31340d58297012e049404186cf0dee038c044881710e9011651f80451ada1e7a022c043147e00e40008a2f1462008407d82c1090e10840208e2f1aae332c5d880ad18720684196880710a636ac51985f90352021417c82f3064a0bd46ef8343193e17ec3f5812501061bdc14d80e302f614ec6de8dc10c62321c001404190a6228401c880908ce118c165865f0f561e9c3a18225017500860108d6d10e9008651980fb148228c47178ccb176202b461c81a1064a355c196880705ea17e401083b71c3a377c1a187611b7a045c2fd8085189a0612010ca41147e089434286870dfd000607d8a39146e28fc01c81f3146609ec0218ccb146205e407a825b04b201a41a28021146e28fc01c8a31146601a41a2842100860b0451c827b03e609640a6817904b603d407d8047022a148417f82a70ae61244172800106de0c2c3d481ad0e86089414640219c5e008408a85210161)) (q (ReplayFast.packedGroup 6 0x28ea009c853145d00360308000800b001451a8039147d00160098a35147a153400084b7146606441408005146e27dc00681b90302034c52089d514620a1445f800f0dce1c2c339814a801b28fc51d879e800b004c5198a35001a28c451e81810002064425b81b900b20a1400783d9000a28fc01f87f501b9003651e8a3b147e227400640158e361c2c0a64013945e214c51e400f80020eb41d58a39096e01643604001800228d2006c8870fea0f0a001c3f306ed00060008a3f0006003451985c513ee19cc52080390e161eac3ca879f0f521e9c35a86ff14760ebc02e809b0142001430b8a3104fe05145178421044215bc08a805f001e28bc02f8a310e1615344438405054a0e54095400f947a0b04243828d0202093c1d3857300fe07ec04a82a104d201c4015400d9462000c5208a3f000200343208643001e004c33f86a280271eac51986430c82013c517805f0f1628dc385858d036200cc51e82c101e600e41a2866f0842011c3548543094e027400a82c1012209c40848593055a1a4c3bb82bd024d003651f8001001a19f433f86fe801b28dc00780210006000451f8a410e1600bc381827f0872014c0128a3d0072040408a8487058236ac0798d57176202b40218c4d002e0cb41e88a330bf20d0c6ef84211c3e1eac3cf8781007a35b412082710a5e00343d487ab147a10e401c8101022a29041608a33044209fc07987c7084216bc0278091005206d40098572801b2f1c6de86230d9e011407483e3047e13d4035876108ea17a437b800d00be20240e580dd00a2023a006c00d0c6237043f585fb009a30e2022c7a91466017c37f866f03960112023ca3d0b0a0a9c01e403381e619bc51984210e16153432a82a310a6101438c82ad145e1eac15e86510a8a0a1c02f809d036204f401940458a86041c25340218f562ec40568a37189a005c1968a330bf201dc0358001147e03cc6ab803900062904007870b005e1c0c13f843900a6009451e8345145e01d4053804711a21e7c6b68761044202d402183d105ea327c3f283431bbe108470f80d51c5e00f413882c90b6a00842fd826b190e01f201eca3d0582015c3eb402991a228f407a8a41090e0b045198421051a02ec0a2838304e21344164815d05ce19dc0b081ce804b03cc4298a2f0f560152007ca3f0ca5000e0008a3f0006171400f86fe800728c40008a3f001e000c33f86a880071eac000800f00b6000451f8025000628dc0078a330ca60d0c2fc884b176202b41968c4d1872061403580f31aae190c32088751ada1d84021829103ce00a4143878b03621084337804505820f94120870b00be013c01e8dab08ea046c5e38ddf1c5e00e42a184a7013a005466483d30bf636f4024405b83661c6202bc0670541005602f80050bde03d41b382ad0212005201ec54d110e195401e82a5066d01163378a3d01e2153444389d50546179c2a2400f800228fc007867d0cfe1bfa007c7ab147e22fc000879f14761c2c381805b005200e451b87c7087200940018a33044202d408a8345054e017c13e805301ea121c1608045005e1e5402a806307e202cc0ae842d086a074402b81d7025615dc3bb800f06d5018e08a803914660d14153805f04fa014c07a84870f521bfc337816f0a86129c2b9818b06c20274083867703ee124c1ad839102d2047405b405588421c2c2a688870caa101415282bd00a9016e00180010e1628fc08188bf147a153444387f50caa275415183c7079a054c44f8489085d01160148a37000228fc21c827d0e161c0c45f879f147600e43e387950006029c2d78853146628f41a282210582121c03a80b5008a011c3bb83f102ba015c3d5812a805328c451f8a2f000200a4320864301ee013a014c001147e00a433e867f0d461ea202bc67500ca087a014c001147e009451b8a2f1466194c1a18627178a2ec46268077006a22fc3ca8d570f3e35b43b080ad005a0cb402183d105ea214c6d5847500521c2c26f8053147a088405a8241023638bc6ef85f9187201342fd87eb01061bdc0c780e30c6236f46e040478d461ea2001c001147e000c2e2801f0dfd00762e2801f0dfd000e5188001147e000c33e867f0dfd000e51f800100061904321804f1762313400b80ad065a28cc2fc8c39030a01ac02b8d6d01e6355c3b08ddf008e0d0c17780db052214bc7178e1d076e00946de8117017a17ea001ca37146600741438047000228fc11081b11c5e17e402b8d6d1762313400b80ad065a0d0c17780db0006387445f83b7004a1e5405a8d5704820f446ef852f00b60f8c11f8dbd187206140358761022e04842fd86cf009a03445e386f710a603e202dc04700ae35b451f80010f2a355c51b8a33003a0a1c11081b1117e000c05a8241007210e407a870b0e0600bc012805b146628dc6de83431762313400b80ad065a0bbc06d83d10a5e377c717828700be327c70e8107055a0e4c1c8808b018e36ac31186cf01a21bdc2f484750ec2178c64385c680b71bfc2a1880b094d00765188001147e007433e867f0dfd007651f8a2f0002029c00e8001147e1c2c5198a370b1a011c11081b1145e0d0c45f87951aae015c6b68c4d00ee2f145d88627006a1d844298dab08ea377c00b80ad065a0bbc06d82910a5e000c70e8025016a090408d86cf1c5e034437b8dbd0bd1015e51f879e808f) (q (ReplayFast.packedGroup 5 0xe0018a35007228fa001ca3f0002000c1d08a33026d000e5188001004a0eac1d680030da6003c51f8a35000a1714520811503f628cc2ef801f0dfd000e518800f068628d40028a41147e009446980031c3a004c6ef8c39146a00dc51985f9001a36ac2348bb1015a321c0ef8a2f0c4e2f1401681f10022178c450800b19961d6464e807d0ef2050423a80810522062462685c51c5e0edc00381250fd6020c22785590dee1df406081e9017e012c72185f3011208140678d571ada1dcc4c881e1004603240364013945e00640098561114217144fb8001008200c42e7812d04fe1c9424782270152046444085b101ae17b448b81310731000e0018a308017002c19a4003946a290451f802511a600040028a3304f62ec40568c8703be28bc3138bc5005a07c404084690022178c1488c4d00ee003c71783b71c3a00346d5869500a617e401b801d0482332c0018ddf0312005451780190ac2228400080310b9e1ae439282270b6200ac4a6401581e6355c17c803b0d9e156400a80d9187100566ab8e2f076e00346d580e701061bdc3be80c103d202fc025801b1b7a3702002ca31146e28cc13d802500020fdc20181f3075a0eac00782ed000a1a5400a86d3093a04540cc818b004e0a9c0d280a306760ae200ac00f146e000434a8a3304f6014c1208a35176202b464381df189a005c0f88a3f004a327c71788d314820edc70e800d1b5602045178bc500ee189c01a8291005228fc5178a35146e28cc00a800f00021a5401283ed193e0bb470e8a41000a13e406a80a51872377c51b80010d2a28cc13d80530482313403b8a2f0c4e28d45d88bc5006a02b464381df002e07c4040829109f2355c17a800d1b560be401d85f9193e38bc1db843301ce020c2278559004228cc51b80010d2a09ec029824113da377c37b877d018207a405f804b1c8617cc3188dbd1b81008637b877d004203040f480bf0096390c2f986311b7a3702014c825014a06246ef80f31aae0be401d86cf0ab230e46438a2f0c4e2ec45e28c4d146617e42198ddf114238bc1db800d1b5628d40008d5701ce020c37b877d0052377c1db89ed018207a405f804b003636f46e04029804203040f480bf0096006c2b6881700de082c1d880a902d50086112868500410096000800f14660a1451840219386202429184a90d0e1a8a009c71d0205003e51f8a3b0f3d003651a8001001a12dc01c8a3e801b28d40068039147d0036000800d032228ca006c00f001a1eaa007c001001e0644519400f8f5628c45208021002604540008417147e003c3df8000801f102c1ec816f001e06bc37f400f801e28ca010ca3f0f3e) (ReplayFast.packedGroup 1 0x28d40028001000628e2000ca3f0002000c4ab8439012619fc37f4005801228ca001c001146a000c25b8039147d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800800000050002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800800000050002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800800000050002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 172, 174, 203, 215, 231, 235, 250] 0x400088000800800000050002400000000000040044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
