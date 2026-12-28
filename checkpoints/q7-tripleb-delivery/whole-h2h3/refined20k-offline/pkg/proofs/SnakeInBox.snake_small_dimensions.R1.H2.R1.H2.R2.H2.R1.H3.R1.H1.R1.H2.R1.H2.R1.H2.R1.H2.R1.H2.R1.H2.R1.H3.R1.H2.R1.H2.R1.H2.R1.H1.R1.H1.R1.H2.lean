import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3646a895)) (.fork (leaf 0x108175) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1111f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11518d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4b88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xced96242)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xcad8e240)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbbd702de)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xd9dac248)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625449883) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb8d6a236)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd7da8248)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12681c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1dd)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1101ef)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x121892)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe05b9370)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xb7d68236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x122814)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11218f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcbd9031e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12589a)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x123816)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394668c5)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc9d8c240)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda14426845) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb9d6c236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xcdd94242)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x142854))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc658523e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x112a23) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11b806)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcf597242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc05792f0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xdcdb2362)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5702e)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbc5712e0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x12581a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1622bc56891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb355f2bc)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd2d9e33a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x120890)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xd85a9248)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43a85d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12689c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1121ef)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x19626c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10a16f) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11f88e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xc8589310)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x124898)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122894)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xdd5b3364)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a869) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10d1ef)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121812)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xdb5af24a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x12622c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x123896)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xca58d240)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xba56d236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xd95ab248)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c629451883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xce595242)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc6d8623e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12781e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef618f8a5c87730fbc531408d811a134452f43b394ae27c435343b183de199c2d785a6875704b41aa43a994a6173431143a583de16bc2d3439f8ece20b21cec835162220ca0c2c18514a50e3646988d5039d0e1e198838388160faa1c0c40f13fa295a1a7c83d069d0d4e18482ef06a30a8c15281cc82f705ec40b834f908207a21a6ca530c5a2bec31340f58816103435640f381e603d40f3434b93c627441f943478eae247447043458fb21f740e7417b94be204c0bd88168537296c5278343062207341008254852f0a6c14b81cc8687293c18883378112035a19ac23705190cbe150829f03990cb6141828903cd0c9677c8f0884c7098c6a7432384c63532190c2631a950c661318d48862b098c6a3420f841e3182187c20f18bd0c1e1078c5c8607083c62d42fd841e3162098c13118a50bae0988c5085d304c462742e782623132172c131189504ce0998c3485c704cc61942e1826630c216fc133185d0b760998c2c85b7002c61242d984662f3a16bc23317990b261198bca856708cc5e442b1843e2eb2112c22517390ab61128b9a844f089c5c7424d844e2e3210dcb7f049a086c5b842a9849a2db2149ca4d091d0a46524847a851b0c04177427d8b8e18aa139c62f0b6a180a136c5810b0629ba133cd610ed6358a131cd430002351212fc7cd0fa229ba0c0c18114a509464c58a5300ba2972114c0890109088e46b88d9039d08865d28ba7043b133c52a4133985207bc6154131988e3124097c12f0ba6175452b813314c104be529812f0262295c2eb8a60843330dc5518c38841f31540f98c568417144452c40e1982a304c5f48a9f17d5031e0708bfe8017002c6078bff0412002c1158233181e031c5df8bcf17c2002c119821f181e031c6088bf717f22fa45f58bdd179a09445de420997a62a72063cbff176a2a4c5db400b84be031c1198bd104562f0c1148bb3044a2e8c107820b04320874110820900163c1c7828b328017002c5a0420984122d3a110c22116b1087610e8b66843308645bb420b84162e1a107c2231729031e119822b043e08941138be7179e2efc5e08bb7175e2e745c782630436083c5b78b7116d62d7c0638b5c84c72dfc2a78b7a84bf08cc115821f17f62ff45f48beb049e2f845e78bc104a32eb45d28a8f174d093e5f58be917a62a62126c24d16b607ac5ae424d841e2d7a119cbc503e22f1a115c21f04522ec210fc22b0466087c10d820f17022e0c5bd8b6f16e22dac5af80c516b908ce1138b90845708945cf42298452089c1118b92845308945d042279712000c5c54225972e07b45cc42238416087c5c2420b8432082c5ba4219843a08645b2421d844208745ab42218442088c7828f031661088e0058b3e844308245a6421f8416086c5b9420b8432082c5b14219843a08645aa421d843a087c7818f01165d087e0058b3c843b08245a5421b8416083c5b0420b8432082c5a942198432086c7808eff1659086e0058b3a843308245a4420f84162d4410782191dfa3bec594421980162cda107c2091689082e105820f1dfe3bf4595420f80162ce2105cb470413292c5a1400b948e2cd2004c00915ae002a0fec00915aa002a0fcc00915a6002a0fbc00915a2002a0fac0091596002a003c009156e002a002c00514fe001a0f9c00514fa001a0f8c00514f6001a001c00514f2001a000c00114ee000a0f7c00114ea000a0f6c00114e6000a0f5c00114e2000a0f4ca4d149229aa0f3ca4b148e29a20e7ca49149a299a0e6ca47149629920e2ca3b0015070651c800a837f282400541bd940a002a0d9c9a10015069e4ce800a83471e0c003419b8f02001a0c5c77f000d05fe3be800682f71dec00341778ef2001a0bac777000d05a63b8800682cf1d1400141638e86000a0afc7410005057639e800282b71ce400141598be2001a09fc5ef000d04f62f68006827717ac00341398bce001a09bc5e5000d04d62f1800682471784003411d8bbe001a08dc5a3000504562cf80028227166c001411189f2001a087c4f7000d04362798006821713c4003410989da001a083c4b5000503fe254800681fb129c00340ef894a001a076c4a3000d03ae250800681d3127c00340e5893a001a071c49b000d034e24c800681a3125c00340cf88b6000a066c4590005032e22b80028193115400140c788a6000a062c4510005030e003844f00090306003844d000902fe003844b000902f600384490009029e00384470009029600384450009028e001844100010286001843f0001027e001843d00010276001843b0001026e0018439000102662198008812f0ef40044095865a0022048c22b0009020e114800481030894002407f8442001203ec21f000901ee10e800480f3086c002407784320012039c1f3000101c60f8800080df04f4002406d82720012035c137000901a609a800480cf0454000406582220002031c10f00010186052800480a7028c0024051813e001201cc09d000900de04c8004806b025c002402f812a0012016c077000100ae0388004805301bc002402780d20012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfae1f58a6287eb0fd4531435586aa2982298c6af14ad14be3558a568a5b1a5452a452b8d5a295a294c6a914ad149e3028a50857b0af452f452580021d1a291c0050f0914864868a608a3f245453040db81b6293a288c81914bd143640a8a5e83f700040fd4509902e297a255c003095514160fa88b48a071f0c52d44ff8f82296a27ec1ef022d0afe15f8a5e85830b0452f42c5858a297a161c2c314bd13ee0f6808481ab035452740df81be293a06bc0d7149d036606c8a4e81bb0374527425584aa296a018c1eb0061061e0c38a5284a7094c52d435786ae29821afc35f14c10d761ae8a6086b70d6c530414183e605020c1c18314a505e60bc8a5082e705cc5284075800601d20b7c16f14a113e60978a4d0bb113de0f785a6838f071c52b41c98392295a0e5c1cb14ad09de13b8a5c84bb097452d425b84b6296a12bc25714b513d63008a5089e7180c52844f18f72296a277c5fd14a113b63dd8a5a83fb07f451844eb8f7e296a13fc27f14b909d613a8a5c89d326ec53144cf937e298a23bc00914810fb64db8a6286d31b9c52c43638d262952170c9c114c50b264de8a62844f26e4531420987da298a025c36306d229b2024c04b0092296c23b8a50815f0b840578c1d183e305460980e1041202bc60e8c130af23052104ca4f01f62ffc6018bef044e2f4c05a40af899e0b245ff820905922ffc27484cf015e089c5f88bd70566123c11082ad049a12941548b69150a2daa274c2c917fe133c5278beb17de02bc113420997d22fbc1048226815f2f4c05744e79c0e10ec704417182e2294205cc23f048e073205bc0b9016e0732270c30d10ee0bc226fcc970c6e326213eca530c5e09f226ac98b09a725845898958894b12945be42c98592301a24cc4991d99134624c8eca899f0b24604422184422ea2247c48f177113264c28960898f08bc52e44c394be1d6444688128983189452944bf8f7a296a25dcea71d5212ec1d78a60897b297c184830d14b61d6440d44bb9d4e263475444b99b6a0a2c6db44b799d61af467644b59c0e210c704407f94b6095403f82568967294c38e84890c5912c632181a503d212be00281e6895b34a41198d26895333e467d8ceb19da337c55a8cd6894f1a9c52b43b385da2a5c17b425984b2296a1d4c12d06b90e0e52d825d150609620c4c18914a50d66095812914ae1c5c52942fb907e20ec53742db8fb61f7c16bc38314c50ac617d831b05ed0a5652b84e3076509ee1d381470711093e3c784690f7508ce3918a588457294c2e88442843f294c4c583a88433296c07480fd0f71083e167884314bd04ce13d8a5c82630d6453040c794aa1a6c57b8696817736d414a8db680170864253820f02620894622813305ae0ac4005821f045608cc6128c13184e2f4c12780c717a630546098ba5174e02ec28f8a4e818f2eb45e080c7182a14ec5db40c7979e2ef45e68be317ee031c60542b185622f7416d80e117e50b5e16d80e105ae2fdc606800b184d129e6318c6c8433320463f84a718de086463844a7844a3104175830f05c7318c635422585c6129c1648c0d044a0b5c5fc44a798460b246038bff184230545508c12859308945fa8bf3049e089e10d8bd8844b086c1588bde84370b2425384a9044a089c252821a895308845d544a7891e2eea252ca5d094a2dec2468b78894b294c5bd805f16f1128e69a80071a6d12866b780051ae1127e52e8d7d048a35fa24ece3b114e38f224dc49b1d3e260474e449b94b6126c74e89831d3d126e5288e9d07363a7a24ccec908ba3b1a24bcee903fa3baa16ccef100123bca16bc2b117c60b64247822b177d0ac616b849704420ac224bc48f177908865d28a55174e08840468a4e84cf29746b18d6104ce085c53041c38386295a24aca55139e12462dd8692891f2ed42728bb6890f171c314416982ea05a446e44839112220c53744818d3229520bbc19b02ee238223ec3a9039d11ee74083671d0511b6529862708da03fc0f4410f91c62c3c47241098212043c2b344799022297a238c69114a911b652984430246189a235ca530e4a172c22143f187e2298a233ca6313da232c4db4465918623140e744618bfe294222fc05904e911764f08a5488b7273445c89c088b30e2c1c78a6c88af1bd437986f9149e294402380d888ab011c528445386820cfc0e644518f961f540f4444f94be205c5878818889b204c52f444b9d022484741444990b221740f444478c7e29ba222c96f0f12256a221c62314a5110667581d919d90ffe327864d14dd00ce0198a4f07fd10fe3c381ce887b18ac56f86288877214c42681e8887329642804437954a061a21ac8cf119a073a13cc27914b910ce64e8cb2886320dc5738830885f206c52f442d906e2ba441a41f79d6207dc759442b83d21d4c40d44299bb237ba213ce4703ea392220bced3082d109619883ea87e72b1c1f944218d62295a20cca5d074e09e20fcc1f91db9105e0fc8eda82cf244c530411582ce045220ac5b703d1104632f85a6881f18c431a8a6e83f33b5c0fc8ed8881b0e8453044018cee19d40e743ef8fde0fba1ffca590a01041e08381ce87fb172c0e743ef8fda073a1e9c76b14c10f362fe8a50822b04540e743cb93ca27ac53743c9906a2c6c41743c399d6074467643c18eb2273446f417b82f6297a1dfc1f90831)) (q (ReplayFast.packedGroup 6 0x1a1627b81ce8b57073c2d584f68d0724cc29146819bfe3852043c08709f511b605e80a501ca11b233fcd51040e354a33dc05b0bb9085610a81fa81d303a406885668cf30d3c4194677860a0bba339c4ef01d613ca32dcaf308c108ae4c5822a8cab39e47444653863e0eca107c20f03cd19262de849d03f215b41718417061d191e35c81e88c8b04bc1aa463785e62b0c177462d9992337a25fc4bf161613aa0d1c1a3106918ae265881c8c53237c09d88e68c4f295c2e286b70a6118960ac81370a61188e52d896f08571d64076c4ed01da140a0bdca5f02f60d3c265842a8c3f25bc45b860a8c3b297c3ac89df0899183652b85d109c627e4253410b86c6042c240460b8bca17b2302c39314a216ec4c188e489af135c52b460394be277c2614601816202cc0e642078eba081c52f405180a6014406e41c994b60e4c0238254838f071c55281c88bff02c4059818e8bfb16e449a88dc8bf7172429841bd837a29ba2fbca5100fe053c0b945f5829207322f9c5f50bee237a19ec8db14c60cf44688a608be304a427e45ef828613f22f6c8e711ca1d542dc81e882ff23940bf88de8bd716e429645e9917622f40e745e78e9e149226bc4d70d72108457e852a8bcb247448f81e8886f273c113421d843a293a0c2ca53086e06122f1c97112c900f611b80b3007917860f081e514d9177e10081fa8bbb00ec05981450061176e37c86f5149e02c41a145d9835606a40e6418f86760ce40e6416f82de2aac0b8414f831e064c0f3403d807a053c0184317862e223452f42498492092c0e645d7918e23240e745d594b21bcc1b445d38f960a2c52d40df949e037c54680d88b83398473943199cae38cc18c45739c1a387a2b4cde31bf915966f18df68ac736ec6e8455f9b223692251cd911b55127e251849e8abb33c4683455999e234322a6c4b119b5152e6628cda8a933314670432f865e32ca16ec2dd191d12b663a8c8e89430b74644431598ea3222173c2ad0ad2383a156c2ad0aca37e2156c2ad0ac63792156c2670abe374a133c267095a36f2133c2670942369a133c267055a0b9c18a8d5884cf099c6c942ad8a920ab42ae8d1e8a93151c2ac8d088a8f15142a68cf28a8b12c42a58cdc896312c42a48cc689630cbc2a38cb4865f0bf42a28c9e85fb0b7417e8c8a845307b4009832f04510b7617282dd18ed0c9e4538326893718f40d084b08933296428b4411917a07bc2e685b30821125e50185dc892728ac49c432b9456124a194c32b0651086e10d8572849b086c601824d0936306a172c21b05ca125c60241f783ee12622b5c56b093115be0fb856e8b7b15ac2b745ad9cfe3a3a2d3ce7d1d1d169673f8e8c8b4739f474645a19cba39b22cfce5d1cd5167671583228b37381470d45999c06386a2cbce051c3116567018e188b2737646f845919b62371a2c7cdb31b9116361838d9c84c7344c131458b9a2a098a2c0cce919f915f66738cfc8af733a467f457799763342005c00b195515d60058ca88ae7300c172421b8ae6086c5ed457397ae2fc216ccee105b10c3e76f82d885d73b8477242e39dbe3b92057c0af19250aa60578c90801702bc0058c94844b0aa463c40af8ae60b8c18782eb015e08946214573855231f22b8c2a918f50b6677182d883f33b540fc44999d8a12622b7cec30931134676084d08adb3afc26841f79d3607da2b5ce9903ed129674b84a4893b3a54252448f9d26123a191ce3906450c8671b8320884f38d4213849d1c81109e2138e4c8ad337d42b2cde10ac7373c2afcdb9095b368c250c2671b1d0c1e6af83068607357418142e99ab60ba224fcd5705cd099e18a849f094235541338d64894312846b9449f893e3602131cd2504c50b7e69182de8567348415944a39a3a0ab218ac55d062a128c68d84ad1a55128e2518d388abb34142acccef0a9b33642a5ccc30a9332c42a3cc9b0a8b321c17ec2dd18e50b9660c824c85bb126c2a282fd05ca30ec60b82dc8a8b318c632449b9802125e5eb8bec84432dac110432596d2088216cc32505b2125c77742d985b23bda192c3250936125c776449b85b23bd20fbc1f71d5e126c75241f783ee3ae2252c4a51d5a126c75144a583ee3ada247c48f1d56126c750448f83ee3ad2191c323093a3912191c4271ca10c86190849d1c850c862138e4e86330c6424e8e3e8633109c7254307860e0c641338d6c863312846bd4307893e3622181c303060e099c6b54307894235e2181c49f1b0d0ba6174830304ce35a2181c4a11aed0ba624f8d8485cf0b9c17482671acd0ba62508d7485cf127c6c1426384c60b9c2568d3285cf128c6a042df86460b7c2568d3085bf128c69f42b386420acc2568d2e8567128c69e42ad86320ab42568d2c855b128c69d42a985520c1c0578c3f05d10aa66318c68849b093418182e705be30f2126cc6318cd0886159848f04420ab412682a90949150e2de8a5488e711cc0248a4e8a8323242d9866709ed111e718830b1c5d053641f883b088e0d3a08bc1ef029a049c08b44bd860a12f2243c30514be273425e40a994a618bc243409394b21462042c1ed0152024c042453d94b2146222dc45b14c500260048a408a7327b453089f113e60eac52b427384e629421c3c38714c514de31e81a1182a304c2bf85790962040452745358c4e294a299c62d14a5) (q (ReplayFast.packedGroup 6 0xc823d7c1cf0f5b172c32c865c8f57063c2da475b8fb6298a32ec5b309ed167e04e87d90ece15ca0fec9dd03f911c64e8865d0eb50be652a847106c5082e18f82f8816b02d41058a4e888f111c2cf47a58f16296a3d1c0ab028a17b2246c2fd065e10cc0cb8c8285ab0b5425a8a5e80bf017c2468a528f4338443cfc73b1c46109a3cec92b1d05071e0e38a568da718cc369466d8cda19ac0e7479b827e07a216ace0705aa3822387c021003e04042bc8a4e8dd3397c7318e7b0b5a16f40fc86e9082e15b4387849c8ae711943a88524863315cc18c47998e2e0da23cbcdb709721e7c52d478d9b1a1eac6c5443f8f1a10fa3c8c52b15f214ba06dc0db149d1c9e2dd897111bd11c657f8470848b091452e444194ae335425b83c399be33d207dca4f17d603ea004c72700110d7622083c314d901f61aa807d06b90a7e4c3898f05f508b614f80f9840208b42da40f7939e1c8a025c0f701f2012c07944a999f612a466a8cde8f0f0db453647858a3229621e9cceb01ba33b210bc21707a5096652d82591572095a3c1ce151d12389c73c83210f031ce4733477f8dee25ec0fe477d825604c23bdca6107460d521b7c36f124229823bcc51d0a36073a3bbca590a391dd62a188dc8ee719bc3adc9f11385081e103875b14b50afe52f82c5151a0afa0fac1f514dd106638c84a6843b017420c408d811a08723b8c6df0006079a3b7c66313a2270a3b6c8e115ea239a3b5c7670a491da64e789c28ec3296c18881c88ebf042c36f46dd839e175c36e47478e8e29623a2c74514a91d763b288308e9322e44f689c28e8722e43a147478e2e175237cca4f0de61be4528804101b11d163318494866b108c19a4107819e057c083474393da0fbc4e141a594b6011c1cb825483170c1414e863681db140c076818b03d100e606b803901b1068664b8c99034206940f3406b82e201ac0b9474181ee03e4536473f94a216ec4b884ee80bf017c52e4217842e297207dc0e105ca03ec5ff46d5852e19da324ca5b04a62b0412d45e78bae179a2ceca5f0daa1432110c2211cf616b43878648844b0c946428a5314a231c40cb8225191a32822b5c2210c9111d6110856a888f111c2ce431988ea111c18c448f8442123a213c447084d15c61928570893f19fc24f42e98cfe0ba2181c67f0605163633f858c85530c94154473d864a089216ec04d064a0b72057c325015d1536192804d0a991516192804d0a890ab6026867f064a0ab2133c04d064a19fc1338dd08943013419284a08a8f013419285471a0d0cbe192804d065d0bf6192804d05f90b96192804d05c90386192804d01c112c6192804d096233822bbc00b0aed16f611085bc83ef08840fb456f844215ba252c22109491276110849c8b4311d42d0459f88ea167a190c44706410c8e2238e2d06451cee23a8e588e7311d472d47378a0e142c0e74735825613f2399ca590932073c289473189521cbe65f8cc88d8f259c4b68a6e81bb1b2c36381e881b7037454080da8e5b143458585088e5729442938af508c1010e52d82890086096a11cc98b14c102360468a54846b08d411c81cc8e53298c33789f107d915e660a857918251c8e45c85e511c91c3e7448e8b089639c473a470d9d021b7c741470b809a0c9417e8433065e137c6424709850a0a1c536470194b20da428b84008dff368452e8dc31b8a1bee25c8da91b163652378cdbf1b8212e46c5855e8dd707e42b684170dd11b9e2948aff094d086e38c866d04351b2617b8637047a180234cc92106e2298234bc6f314a915d63a888de80170c942ba8697190612ec373800a8d2f0aa400544bb832e31ba23ace53067a3952192cc370a8630e2110c4bb14b90136026822108e60c92026ca51009a08843648a4f08ea0c92026ca5b064a0134110467f8cfe1a6452d44479c6238bc18984470d2e296a189c313149d1ba677382d88dcf089405746e587420e22371c4df18e1013e1d083548067013c01980308dc336846d446df926a24cc0f440fb982a03ec60946dd8e9e237a115c22b14a51b6e02c85ec8db323044e145ed807600c20d1c0e301de159a0bac1750345066e52d81e90bda1d540cd85028daf29542dc852d02b2238236acae3085d17ae1d183888b7f295435b85ea879b29444bf85bb079916ae0e785bf0b5516d610981fa8407080c10088df12de296a189c5b5112a0c4c52d45b59122297a01fc03f006109ce14781e6811f294431785b504e62b742934087811e021a369c62f03d11b464f886cf89c620b20cfcc97033e326226ec4df190a0c52126cde71bf6384210dc4dd094d038610d80e104991b36045814e8d930c9402482208d8b36fc361cd951b51192e64b864b19311b0674089351d05009e06d802701ad065e64b8197193105360a6850514dd1afe1a78431073a1d9426c81e88b57088c2d5413194c204c455d835c8d77210426c88328d63398c73a46af992e190c64c46ad99823322350c8d70d41112670384491c1104d62958135094d1aae4ba895a8d5310bc086844c8d4f23043ac896f0c511a863a685248d3f090c11e81cc8d37325c31e8c988d3335443ad8d528d2f38bc18b8e308d2b33ac3638cec8d2723044b785b9078116a62d484f68d2316e448f88dc8bf7295c35b85fa8d1313140e74687811a133406b4101982a304c080810503cd) (ReplayFast.packedGroup 6 0x188c30f46e389421b8a439c4cd10e5217635e81e6902b1f6c40a46e388661b8c14e46f19b4229746cb8da90de111de452847690b71d642264723814e02fc2dc8722909f1d5c427463d8c7a190c0f4483799d633d2069c0d301de14d240cc1f103d11c2e30e8b1708f115b627189f90fc509ce5308e6f1cea09ca290c56d082d12363b3852084432174183881904410a7642d88370919013614e885b106e0132131c29d10ba098a374c85d0dd11c1e42d88370e1515ae42e856a8ac70a742b14593853a164a214c29d08510b7641b82dc8a9b20dc42d854c8a8b20dc42d8544855b0a7442d88370e0e0ab2250c8370941151e41b885b0a8d0cbe41b885b065d0bf641b82fc81c320dc070443390b610ca258c85b106e12c22bbc85b0aed002e42d800b1976334a0fcc85d03f1105e42e841690fb0a746ea487b90b632e243cc85b196d21d614e8dd688b727b422d487391161872438ca6307ea2acc10445c794c2171c48f81668c8f1adc323486f816e0bb20e4ca5b06120722133c85b053a20dc6d082668dd721742b786ea90d720740f886de8f5f217472f85691c2e1ec43c087af0dd121a60038a6c8eeb150c4708b1f0ee9219e4b8895a82e7200c0b94865939e2952431c81d06ad21862d987388ab3156415947bd94c6273c3de485f957a094a08fc96f1182256a036c06f00da05e208cc11f023213f242ec85d14c23b3c4fd8ed090bb3b3c2098ed0853b372c14e8dcb0fbe373214eca5f053a3732254cce50951087610e8a5c8d7b1af40eb8a5690b732b43f68cae8e63295c66b8ce30e61174e6da85d31b6d00a601481e690b30c2441c48578e3a1c0242ac39b109d0116022828904b1214e3c08e78909f247447345f5829617d22aec55d093d212e67581d519d9211e0eb8cbf19da33241e14845863e02b4178484383a61c2241cc31f015a0bd2172c2a705d903ee41b82e501f520de5e980b4905b332c66f881a8fdb1fb452c482b884e36b2414ca5f1116133423c42f3860a02b417948278f121e3c0e747e192de239a33fc65f0cc2073a306ca5f08f22c6428642e58af20b9228fc98b116e257a0b3c1671622147a17fc31b05fe0bc21dac14b02920d42192ca570e4a183206fc02b01bd0b9e1598cf51a150b8626581e885bf0b841f6404d8e0e0ed4192867f009a0b9c71242b38e0e0aca131c7070af633941318cf90b1a343c2c882df0852109c2ca8dad088e370c2d18dd70fc215aa24fc707093d209638382de8b171c1c2c548238e0e098a133c70704cd0b8658182e0900726044018a5a90430a2c12b46cd8e3a14d2162c2c505820814366481f87f20fec0c840df949e010406f48058b9615021b0c12d06c11dee2e7812f0b961dec5294801918a1972356ccf9095212dc356410d821a201440080ec903b0dbc34c81e681bb037452a4651992e194464c46958d2a295240dccf7197e152a40cce5f1cc51dc634c87708f3719cc3cd84f2872b0e544c08a5a902f1c942e886b284e7112c74240bb9b6a36dc05d8272902b27343a445278a4e2b7427948138dde1bf4537477186de1dc2408ca61009e0e84034c06906bd013e0278a608e27005c00883508cd31bb438983688ccf199c33481ce901f36d42288db6901b29741d6805d04e9201e4038a6090170ebc1b98960901304bc2e585cf14a629841d68354900f0eb41d54803873625c452847079a32077c68b40af8e0e02bc3ff8c8c815f02bc65247ff992e32646428ab1190510360f58247071210d420643af875e29723fec4230ccb0a6433b457f8b761d6419bc8dd163a237a03dc57f0b0a07a203bc07700f60b0a048c09101020b0a06aca4f039a180419b40618116035403082c2884b195c331866514ae298c2058299084610923fcca510de61cfa1d5ca6108160eaa3fbc78b116e262c4b789648feb052c36d47f391c22c3447247ed8cca29523f5c5130a2e073a0caca5d00ba0c7c13a4191832a064453647e7918210044e147e3905a2c5c41747e19bd63a246ff8e791c2a1ec43c047d598e212b45288ca11946065c3e9cc8306291ece284872d06170c2c52d4581845e16021cfc7ed073d1ebe3cf84b51c2118be528862f0b6e13ca290ca610ba2262c290425184a2060239dc34f03d21d9441b458186020bda2bdc5810af633ac6768ce319ae2ad466a4739939e237a0e2ca55139e042a0dec1c5037906fe46f81bf11c516864ef8a548647144c28b822285d30c8c2d042b385660ba2154c2a919491c1e0578ca68b431ce42d043078e7239a2181c3030cfe0c1c6cf47058606366a213c3031b310ed6213873a864338a419043af875e29844c583b514a5104e4fe841314ad0ebe1d78a5c83bf1c1452a870703be293a382ca510e0a29523d5c4650f5d005600a87aa8ae702842b945e78142179a2cfc0a10b3d11c63ed84708013263c00446f98dea1be23d1ca590a011b6e05586da8d431e24350424f849e296a1d4ca6108160ea2114c00d045108fe11f87b280af015c3d1422d867208b23c3ce811d0611ec3c3472d8e5a297a10dc21b14ad12fe25f8a5a8f97197c2d784f6895b15c425646e78dce295a3e4c7950f26073a3e3c9ed05c11f0e3ac896f09d91f064e882c88f7f27c416447bd8cc6089a3ddc45303f51ee62d783628e071d6452d449594aa133438184948f670ccc2da47b19c4e)))) (q (q (ReplayFast.packedGroup 6 0x11aa0b1c163075e134c46188c50ccd1446572851082c729444888a4f14ba296c1848047075e094c40187e512ba058c46286668a6f335c52b868f0a6e206a457c8af192d252e74087711d051b664f886d8868708b41a181cc8c7b325c31e8c98928f379c4594943860e1ba243ac26906f9162e15185b4858b297c18882c480c3293c0308a5e8607162c181482390460c0a2c6c58b0b190bae411858c83f307e417542e383f20b8a2c9c8750b25250643a8dec90f721d46f542a9855221ea057c0af10f52096688882490f3328c43c493f8fd6296248ac7eb14b1199e3f58a588b57199c2d549118a0229622e3c5c714bd220628c8a5886e70dcc52f4045808a296a366c6cd14a515ce04e8572802b004400a45e7813a179a439c50114b10ca645e83288cb31964440480b90e6297a0b3c16714c11f96401880a8d431f94350429380be0a4a458c7b11161127e488849e886b10d448a42f385320bca2e7c5cf083124ee2d9891c91e7305460988f3020124e614c83050c6d106652b84e3083124d63e68504925708340fd4927835206ac11a4925828a050c0e645478a8e127a459ce151bf622ca491c22f06122164423cac91089070e680845a806f070c01b81ca8ab333d42ac46c585321b12416c847105924866f98dfa8a470d3c2f2852303d110062008814851b0a64146491d92de1d6446f44ff89fe2c4c278491b9bd237cc6fd45cd9be637fa2a0c5cd0a811d764fc8647069e1d7248bc5951bfe111c70a87b106f339bc5308e5f08960de248ac8270e9a073a489c4330a91244665f8546921f0a642c047658912159a20bc49d082d148e3b287570a45243652b89f909c61c942e886e6844b089443c47d58faa21e247fc36915dd21f66e0887c908f23fc67a426794a632140cb82668d8b0c0417a424d9c2a36a43d88dbf05d20934110466b8d8a19aa29bc433000a211c0d044d1886614dc64c4261982a304c1308100882f07dc24781f909a20bac20b82d890ff277c43f4909886a134a482c4d70bf607a2480c1f3017523fe25b8cd68a6f31c429b8a508a3f25bc28f48f3800a01ea0bcc1790a86237a42ecceb19da075442e457997d2293c6388a5117fe15e414e424d90fa09343cf468f99ae33d440d88f307a5075e6758ced03ae075419645098d1a1a3c28448fd860e39e2194c659065123ee6c68a5b14ba368425c88a091e71abc21948ed98e229445298c85032e22aa475c03b149d23866d488ac8a6f10cc14e8537192d236e687882491b33a0440e8e8291af0c1c37448d588ca2582036c06d03cd234e650887884a7094c12a48d192ba2c7c4ac48bf88ca258245ac80311822582459c7b11c2222c63c0879f0dd122be24d8c98915b36fc43e426183e601ea129c26104a50ace67a82b291570c5421942b39b52342c1598d94915325bc45b895e8ab7370c2ca8875088e37ac2d18dff0ab5228e2198cca912710cc2a5488f891e216e26884168d8f1b1c4b047f79b2e36a23c1c79f1b2a38446d486f19bf61afe6df866b90fa379a32acdb5051e36da301c6f110f9171e4e6885a8ad71d643f04561992e32640d081f10c79156e3c1856a891b37ec3d0447d939a270a22dcd0b056510362198ccb19bd0df61be8a5a86ff1b1443e437d84ba2a1c12d43798b461e0432a856a86e71d644e686a886973a044358e82812b02541d08a5c812b02541d38a5c8653173c32e426f8eb225bc451421b93be187a04ac09514a629843fb821a843f1bcc52a421b94b20df44498a4f03920dcc44d8a5108e61fe452a40959126296422d8a4f06fa0dfc1bd821b043e1fb40d48a55012a09bc2468a5c84df0ca4528409588b6086c10f8a55035206ac3f68a5914a629844498a4f06f20dcc1be837b075e1c7404a837906fa0dec059860106a207ec1d9826f14b9025604a8a5d06522944289834b06f20dcc1be837f06f60ebc0f585ed081a017c335847c86970d440e6834b05d91236056831f0db60ede1a882ec869709bc0fd432994a61c742ea421b94a629645308a570e2e086c115410d861225bc4ef8603097a1314413810c843f087c4498a4f08b60df405a87fd14b2294c530837906fe0dec1d7871d091a2974422831f061a0bb41db8a530e3a0de41bd83af04fa0ca4366863314aa05ec1a583810aae1afa1dbca510db60d440f78a55076e23343f5448d9126293c1be837b14b60c244228a5c865312242ad8561111d087e05a8a5914a6224c527837306fa0dec1d780950e3a144c28b8a61086a294c2e38329091a087a335c7890e99167e0e78512891b12242a78553111d0ede14c835114a612340f7848909160eda246c443025e13f42a183bb8eb225bc4ef88de876f29842e389df069e1cb42628329904e167c0e743278972362a10dca6114ae27e42e883250436122c335848c813316cc413409594b60e0c184809505e1025e46589ed0edd025604c809704d202541db832706520eea451c5b911d122862af85628e9b1d343b5489d90821cb244dca5b0612095222dca6114c6116a248ca5513be124244ac30905e11af667586bd19d90e962e683a49127140452c489194a225c4317448d839e10d4246488f869e0e72443c765086122163ac847885f30be452a45e3916e178a17cc9df0b760be2371cc830dc6294a362cda114ba296c6c684b90d8922062e5880090ff) (q (ReplayFast.packedGroup 6 0x29841af8aa906b50836147820d02650af610382bc841f382416a820e940f051c5284a0594be0c1404482bc9407080411f4a018a0229624ffca590dea19fc4c849ef93de298229dc1850312015429d42c3840e0b0a446c88d12b9060e555818293fb0c1441c482d92e225bc528804714b51ca641687d486db298c3f4836d16421ca2274c663139e13a20e2ca550cc629542dd86f303891eee3dd81cc810b02240424745811a1d12352c6a5090127ce530818f13df084440349e79c02166c22385a30b7a07e4290849d1d1239e43c087b113c7248470b49bd937a29524f0c45d139e21c24eec96f12b5275e52c85009157234c26f87d490a3320c5298a5118de137c455406980d20d52424c84910a229ba3beca6108161df21c0c38113e20faa4e5c4b51bbd271e52c86630ba912c6258845a86c7023434b83628ed3198c3b449b58b761ce2139c31904e5189605c86249363273c4d446858cc6073c2eb85b30d0926a63f487488dcf061c0978185082f295c38c86e684e739bc7328e7504e63a2c20b43b98772298a446cb2312b520b62b88a53190a32344d445f999921cc467286ac8617223418545f794a2293c52d8047007217da0b8c54303be01242fc8170896303ec2b88c8d11a6332c258882d14a926be1c983950782296a4d3c49d0dd5245e72f891684170c14105468992e2256a076c88d060a03b2189c5b30d110c3668082ea8343335c2a3419f861a0c4a0cccc971932068452884df14a6067c0cc481b832601540c2472b904e15cc0e7467990363a1a30ac46f0e5518162fa8393071117ce09a86788517090414543b988160ee221ac423134d10761a2843484f3195c52b841d081225aa03cc27900f209d2119c21704e902ae1198614806302ac018447386a221ba145ca5513260a2c28042f98ea217ca145ca4f138e296c4d881c914aa144c17c830913be16ec3798971136a13bc339875108e61924145860514aa042c33f85168c0b16dc29142f99362296c18480430392298c52a89df0b761bcc1d38a61066225c4277867308e6226c3028a550de60be2302ca57075221ac30289ae85f326bc17c49c794aa144c4ef85bb0eb225fc46f89ae8b6f25c445b85b6871710a42ca438387160a1c1c1453f86120d44105453b8242079a0bacc1500f614fc29d81749383053c0c646258fea07320acc159084218924dfc60105dd26f6262849093771bcc2dd84f28b6f16dc48f810e861f132c187479b8e220bea34ec8bb0d390be652a82f90b76277c265810f02fe1e6a2c3cc150b0e304a27ac63309e910ae2158a5a87ff20fc1ff4195842e0652443c34f110e07a22bfc9df0afd19b652b866d083126e63a8872688b308440f344158bca2394427841484bb1c2422c825c936f1e6c472457f92fe15fa464c7c90bc51efe57785668b6325fc2d888c907810db6531866f0f7d06660cc81e686cf0db41b38a6c87ff20ec1a7846f07fd1f0653186630f811bc63cf86f11c2126d64b889df0b760cda4d9c66310291ee632f87b88a2305ec1a785109363081c4b88a550b76277c46f88c511861faa4d7c51708c918560978615030126b637983689353137425d88d28a5f1c441b443ff87fe1182294c5290a5e2c1452b479d8f3a3a024d3c2410ca5269618e82f0849f093c23246e184ca36d437049a3884601cc4cbc341132d26862f28604933f277c0b142ab856e0aac104499d88160d824ccccc90786116a2e1c39304f5137625688d309ba21e22d4c5c30b5121be18f886e8c9f02fc06185b70f36237201ec05b00791416460877281df193c1ff80ef01fe0bec28249978c020d4a4c9c6630de626424b1ccbf1992258c52a42c985922c94113499195de0da24c6ccf5104924263c789089307200c45b895e90e703ec4398bea8227044c46f45cf94ae27e42e740d9808e0c2406c4829962e20a24c0cdc30b2508866fd82208e07157425b8a548a9b29542a684b70ab913b638184ec92fb132c23c497b817607c440749479bfe1664223894692f3332422048e194ba368425c88e092ef0d3c32082fa8b1708f42c544d18dee0da216ccbff09a107e60fc82d892d71fb433183ea92d3295c38b86570b8922764ef86a989962272076c6a901da10ba105c0ad041524063828dac8643384c19046279202203a042c1ab0109171652b85c50d6e189a315c8410c551086574842082770e541c988e711be04ec07649179282164c48b45e98b661fca0b1c1cf0bd216cc46f4095812a058a4b1c549105920de0d483868ed706ac1c3406b80d6079a34ec7510ed5072652d823703910c3e32b86470d390b8e171830e8443385470887b1044114de29b88368c4f10845748626827f04fc46e463b8882116a03dcc1500f6304a31cc6390c7629ba4abcacd0411254e2ee835292a303ec5f587a2929b038418a493f9b8621ea43acdf30ac9123e1a882d683ef399473a8e8b093a07dc171848f061d216e52d822f121e0c0443a416394b20ebc0b184d311a22314413851284a7011c18480d682c7297452d885b061229645288047075e058c117825306fa200c134896111a2231449f85130f9124fe17880b490b72964527850086f70c8417442218f3e08820b1c37b02c5123e42d848f1d0e206e72f85c08d1f362c347450589061412370c6e111591a3e251887d1b42157a235c93f0aaa) (ReplayFast.packedGroup 6 0x341f183d900ce0cf405b87d501c203ec5ff8be9022200440068093146d044652d8a23077a188a05bca3d016e090c52e40b780ce28f4008830b016e024c008800d07b20f8c17687a312a2293c51c40b7816e18042bc40c7812628f4008800d07c60f6403380c706161f540708bff02221a7c52e411190de2972063ca3d002200341f183d900ce031c51e8011001a0f8c1ec806718e2294428781110f4628dc5f58a5b14ba194c33d87d2818f147c12480c710de2972063c375147a0034033824914a2052c00884ed07c60f6419e87ed0af202cc33b81c914be1d64063451f947a004400683e307b2019c3d18a4f146e147c52d499999ae32fc68089988a6f14dc22d4a3d94aa28f4112830b14b223b407d8beb0a01194e122878b0ca6297251eca3b067229840008a590822199a3e9c7d305b1143e12280e117fe2974049886e89db01cc51d84ed00e60f8c1ec8067001a143c00684ed07c60f64033809307661a7c52e450f949e2fa407d87d5061615e452c86230a1d28ee0e187d512a1188e05b82ed0d3e29720e1c1c30bb225e2276c4ed01c20ef45ff43c3991a234a0d6ca5719ae06b41e144ed8faa0c2c276807314aa1f5465f8cc912ca0c2c52c8a3889db0ef42bc417197d60a72088ca4f0f45031e52a8a5f13be28dc4df8a5b033e25bc48e862309da182c0b884cb018e044423c4a3994ba019c0e688ed18e2294433d831f19060c5416c8beb0a0128de11a8a35861226fa519cd0111b506be0dc81af19ae0f0e67583c292cb06ac22081c284730cf44ad8965066208e2185c9631a02116a046ca5f085e0c2c04645f78d3e27f214dca510bee050c0a2829a9463232c26a48bb917615d2517ca5f0fae10ba516cce319f128ae494892f14dd28a6232868894471e2c4ee49a181f615c426e88ab18de0b7408c81008b0325bc2c046a7939a1a9a495c4530b850a4e120829290d3209c08f48198ca220623d2c4530f49145628a83290f91217e4b88960838b22e452a81c5139e26822c0c82d1006160452d480d91de23920c9c055032606323b6c67f10010fb61f68a6282df1dd43b688e7100605ba165ce071c120b2c43488488bcb2974109880c8bbf07a432384db0d6504d652b871909c604d22c0c85f04a9123e531840b07e50a5e2478a628403296c1178301052e08042ef858104ca0df20ffc1ff1255059e31086190bca059a195c75503d10a4e122822f14450a0e195829284770a0c11d4255900620b412a49f594ba368405d8590922f297425c8dc31c3a3af447089169313239c57b88e2922f37cc48b46078b76181a390c78b12de223223bc9f50e42262423b49ab9356298a4eaca6f13aa182a128c3af04a1289e4248e08944b212c47944af909612bc1e9495993162562443c0c1017a030c4fc8886874b197c46783a48f731ee452a4a239152296a510c97f11b926d619889b4879b294437983cc937b295437989bc8e8337cc25a8dfb1c2a38441b2c7b10f3e0ba44a1404b80960d941b587408937326464b8ceb19da1af4365849a88ab16ec27740d7949e077c379845501ad287e65f8549143721cc476425b8d7a286a11dc20504b500fe0a5823b007d1d960698764943b085c4044a1b896e0f4c52b80031096079a50cc8b70e4d233652984890c660d320c5c7db0316297a3a6c41714b101be466874c805301bc0144a1794b21c644d6c6571359087e52c87ed043e1fd240cc64b103206624d2c22f1349285617888a70ad925e652a8cbf12f1284e3f6866305ad284652b85cb0e2e191c21049ab918226aa507c4e70006083a4fdc3ef0ee526d61c982310dc926ae4e78226823708dc30241138236044a1fac45d13560fd24cac97f1369264e1a08350932339bc4788e708b3b0a6421189e082ff16ec4b8817e811b14342ce808d01ad255e14585c314a11f1e4da8a54806b00d40e343ed93da1f1c58183ec912f1e7c43ac8751c250fc6531895707e111f63ed88c108f9129e097812d094d082e14c820a8f67078c02e818c8e8b06a40d580b88e0f051c2f546e381f61b8a14ec707053a2942209c41313f62982326c7b3040e095205fc0c1017e01ea154c2a9192e02bc39e8c7118de2abc64c453f949e296c18488968523293c024829081db0c24076425d846209721ffc3ff14a104360868a5e81df1934077453b8a76294a288c22f0a7d12c62888a5e865f0cbc258424f963e093a327c64f14a11cde39b8a588db31fa436c426f93be09ba106c20d14b91a5e34b87449037206c5294159826e05624c1c99314b10e0e118838281b3036452745c38462170a45ac3931305094e1298a4e8ed71dac5314837906e298a354c6a914bd13462688a58913b227452f4791872622d23a6c7d90e99025e3ed80968a630ebc4ca44cf867606a439a43f394c60fcc1f5422794c6133c58d822685431e4452b408585420212210ca57084214c2119c8a7046519ee121867a8feb264452c4247848e1fd22c5c3390b15083e1078e06915722ac39444dd89ba1f523e3c7c714c5283600e80190331007e011801f0331282e52c86630dea26424ecc039029d009e0ef86f5004d19a63348a5893a723044ee47bd91821ef20b7c16f14a11b3e4fc86ce83e707cc273485193a6276453746e38dc6214220ac97108290b261648a628f4b297412285c30f49215e42b8a589413))) (q (ReplayFast.packedGroup 6 0xef43cf82e90abe0c1c2b18e790aca16b4139439b832a1f8a11ac67503de145c28088cb019e02d452d82350736028c200439b94be23fc0ef839b130629521cdca5b061229440238a5510ca19742d9854114a60a6c3c8839b101909b60518517080103be35d873b08de09b407784ab0f9a204c3fa438d93da154c2a7839e819f004c006838d07ba02d4235824506a6296c2198a5f019e1e24200446b8a2e10cc52f87db13da273434e87e6888308dc1a9438d8866297c3ed89ed03da14741c6876f14a910ce1ee80b50a3224e452e43dd8a020f721f3c24513fa29721f0c4ff14b50e7e3ed839f106620fc41d82fb10261c5438043dd816a295421188cb078e0f7c0f6809714be0c140448a05040e0f7433180d711fd0f7652d896f10c221a21ecc96f0e710f5e47788e8879f277c44243cb88f218340cf82f6840b081c3ac81c880d72944102839300d50126024804709dd0f064ef88ba877b15742a3869514490ede6ef856910e90e26271874c86eb295c32b871909ad0dbe7408e8312660dbc64b8c99141a20641a58a510c860a360cb8a5284471fc4531418b91862954232867f1379034e43e8da10abd024e0498a590a25024e04983e107d20f5c1f387ed048a034c52c818b051a297c11183e107d20e24527830905de02d2111ca5b0f121e3c413822303de134c3fa83750712229c52787db137e067c1db821f0bb2295452889d10ede1bb437b867b14a616ac14f898702f60f2c2c18934876f295c38c86d1143a0a52146c18b01260f84122828d07c20fa4122882703de02dc1c48a4e851b296c14680b4831709140c5809307c20fa41db8a4f0cee02d21dbca590a010b6610388608317296406980170022024c1f087ed048a297c0c58a590a01062e52787db0fea0edc52f83e907ae0f9c3f6824516261e3c413822309a60ebc0c58a61042600541aa8207025e13dc52a8a5f13a21dbc37686f70d1a14e428682d914a50ede52d83530169062e04b8a54829b295c39285cb0529034e1db8a5312aa253c52c809307c20fa43f682450fea0dd41c480b50e3a12644538a4f035e19dc31b8a5f0612062c52a89d114b61dbc37686f70f1227944f585ab02f6034c23684890d9a19040a643b7928a255404983e107ce09141c48a4f14aa260c52885c30cf6296c41385b303de0f0452f86d501690e265058a5486eb0f841f483b3149e282c52a436194c2084c403435993da13a2192c4e3105d0b364e783f0858f0b341638190862b08dc2118388861729444bf846909dd037606180dc8487368412142ed94c61f6c3e042d9853e2582140cda114ba01942c88327084d090e382824284eb091411789dd14b5090e6d686fe847b1f0c52d422b861208bc42241f394ba0c7c2f241c394a6320c26f83c2837317e446d41b58de61bd44758a50835f067c31b41ad8bb20b5a0c1ca5708421c6c3cd41718dc6152a0a2c12f06b2110a079c1f3041d03c65138e06816f0c144df40658b1e36846d6403194aa00c45ff80e10faa0c2c2bc8c7100ca295c4cc869510961e8c479817080cb29740188bff01c231c43ea830b11da294452c857914022fac16c83151906144c28b867b038600043d540598b9619b202bccbf0bf100c60188a6114a2015c5278beb01f61f54185807111da295465f8cc912ca29740498923015a0c7c52d80650cf601640e1842300021354467873280cb015c5f580fb0faa293c52e8a55061623b40188a6118e2320c03283150866007c34d86af0ba20c7c0568a590e3a1fb419289f9036a06e42ef800501e603c402f822a80af1fb452a805680cb29546388a510faa0c544cc849b0865015e52c86f50fe900c60188a5c809703ec18a403180621f544a840319a02116c0188a5112f2060c02b8093015a295452c803112a2340422d8979197e33240d781ab0616015c03280b718e22944491831f0d3e296c0d6831f0356102c032814500ba0eb40f180590bb203c420d841f0426012c1b041ad99060c54219869b0d5e126c4cc811114be06b452f83dd054e13844ef817a835b20e432c87eb0fb204320c1ca5300ba0eb409681e30305044614c85f680af293c3d14031806203ec5f58a590a0100c63ea830b11da31c402b8c83062a10cc5288031022206b41218a5c835b070c11e8a5c8223296452a849b133204440e18501149e1b6c52e4111800211aa073c41b083e29b2038c00f002e070a02bc7d500ae34044bc845a80b31a7c33d83b680af1e8c3ea8a5503c604b40d481ab061629444768a59016e293c02c8a4f14aa2944289851700ae06a40d5869f14b9015e02b85d900021eaa02cc9990d7a016452e83ad00ba1a7c18f818d133a0a04041814e80b301642ec821314b9016602b824314b900c605b8c7114a200c452b840b14aa32fc680845b12a21f541858999199223b424d86bd035a10cc18a8c83075e262c03e8a5d029e1eca018ca590062089418588ed01f62fac28040318062016451d80710b16297202cc0311102297418f83af1476262c109827514760a8c05b80e705da0f3c02c8d0106aa1f5422d81b714aa1cbc220405981f62fac28040318062016452e403194a21e8c527803b0062090c52e40b794a2019c51e800d016e294c112830b11da038407d8bff17d2015c34f8a5c818f109c2c88dad0852156a05bca59018e29841988a3d0022) (q (ReplayFast.packedGroup 6 0x66233ac9cf0e85194e289841c8ae313a42b84641997e18b4320465199ae337c52b898d09ae0c94321ccbf11251906048832505cd11fe21187a485070a0c23f4639917a1972317cebd002a3aea24ac663197e33242ea8a53190a08940cb849511a62fac2368c8c8bab275c38e8beb0baa31c407d40e1873e03846468c71190a1c742ea46238fb6270a1bdcdf3096a37ec70a8e1106f513fe49f86fb09fd185666f80908c1b29444bf862f0da618540f444dd94b21462164cd0114a629440cb82251146287c0484053802a0b2201ac0530069113e117889485e7365426e419f863e02b4179884505ca067c227408f94a21bcc0474609816a0bba2f2c19f05e1045e00785d9022d177e6cb84a289d7034427545d1846e0c242e7435b94c20d5c566835a8b9f108c4df423b8476296a2e5c28b0cf629422e3c49711261c3c45742cd88ba0b3221bc43714c516a644585c68b273a044988e82862b0e4c18a458f901e296c25c8a5c817702ec52e458984ee13ba2c1c0b10da9033e2ff80ce838703ec0e18c708a8b320c2a244ed94b6297425c80fb092e33242ae8cdf11f60b9c1bf84ed1bd239c44f3457189fe09de6d08da8826704cc56182768a57016c450452991b620aa055c52b015614a222dc8f510c50446122822f022103ee07d88d310f21ffc02542c79cbe37fc2cd84471ce237ec4f189e70f623a0474186c112861a642b841e5845e2972048ccbf14aa0b9c22d84b719ae224a03bc09100ee0d5a0c0ca53030206140f282c7029d15e632b87468aef108c42f45718f3e283c708456391a612ec2a343ed87de0fb22afc55d0ab7224c25d849686670ccc109804e8aaf29841d08a088aa737a43d7455194be277c286454b907e18e44bb426d94a225fc13645499376294222fc4af0e6102e652e80b908be0732234ce5f1bbe24fc4508597076e111c70089e30f3e1ec446b43bf8096224a136c46904d9074e0e983be8a8f038446988790ffe25322a2c39f191a21e40e1854198e2253228fc51f14bd14c652887f90e4e149e2348464851b11e44518c7109be0a34637451f8eb2277c414880a8a3b28045f541b98aee06e21efc4ad095e15ec1c683de8a1f12b4257857b0e620f7a16ec39f05b913fe6e2887a89f337144a044ef9b8a164a276cdc312810196382806489d31c146d74427884e019226ec4271b5d135e67b882488b733dc22d42a985523332258c2a9199d002e154800a815f02bc66644af815e333a256c0af00150a7614e8548892f0a742a54479853a332a07dc0fb095911b607d857081c30384256425d84ba296a086c305021911ae35b875c835b06b453143ff935a29621f3c65f142106ce3c583e6824718240d981230a6213e424b899a879f0f3c52f4275848209d20a2c129028909564b7825484a3262c12840d78dea035a1eec9db0efd0e0e3de8a6285bf0b7c531406f8f1201ba0acc15914ad0afe1c18a5a84e71f6434e40dd814e037211cc50117d603ec2b880af1a020f74235850117d603ec2b883ff14c60afc6c682730e521f54455871d0baa1e1432b86610cbe02d428b8a5708da1f543948393084608dc4ba87fd14be10744138a6104721c1a236c975104e29744ae888d0472248c1d78a6113de0ea45ff82dd0de61fd4330865f020209841b889710b76145c3f584650e96238a139c50117d603ec2b880af199e3404139882311b632fc2fc43dd94a231bc37984dd07ba195c3fa446b8a022fac07d8571015e320c64688ab04e6333c680882311b632fc2fc4455907a1d8c216443988de1edc3da84b08867198432f882688031b4c30343dd84e60f72136ca510de61152121cd01190a0aa452b8cd5048621cc411872904d90e6e64282a9044a09cc680882311b6286c1cd43ff93063404638873d015e002c65f8ccd0af6208c46d85f912a21f520dcc57b03710f7641183dd11b50f7e46d8822837306e4411426d84da236a1eecccf0e610e7e07085708737333c66584a8857f340417582bf015e15c407d8beb08710e3652b8cd5096e28b2192c6bd141a1944257430389c627e440b42bf801615ec65f8ccc84e7002c667857a84db333c67186ac8487335452b800b0afa15ec25b8cc1199908fe1458a06846b077c3fa405b8a8a016a119cc150b12304a10ac52714a107ee1208844834308bc3624015802a14045274015816a00542118a5d0342146449c8a5f102906863318a54823f1c4c11f41118d56296a02dc7030341005646589ed0a2e00541f7805a81df0bd41ef82f0819f0f6c1f282ee80b71da452a40158a32232c06789ed03de08d426984d5002a0ebc5298bff14ba155c2a881110d3e0e6c52f4015823e07bc06788cb09a6297434f84d514a626141d7867508ee27b458980150fe20a641a889c314be19ec02d89c5139229442d4838d01de227c573823310260ffc4184015802a260c52a40158a3207bc06788cb09a6297434f80b504da297c18282f5114e340433a893911fe0f1c1ed8ddf162614045f580fb0ae202bc00584d50e52333c2bd8da1190a294c4c285cf1c3a11dc5778e911be627b45288c7111da19ec0cb8ccb039a12a446d8303050210a452a8cbf12c6134437682d9002a1e9c430401588b603c410a8015057e07ec6c58d9504861654737884904ca1b8443d83251b6a379c6ff8cd71bf6278c2a58e110f62) (ReplayFast.packedGroup 6 0x12e46d08197116e112c2798bff061238746c68beb03ee01cc19d83411cbe39bc2988e910ac6095423684af13f2138c25b84b51be612b414c82a71bba221c235826306061acc4518c850b9201ec25042558c6e02d2039c9f909c61c641948657116e0c244ef835102d60bdc000833f00e6229c2cf82550ada0334427895f0c8e240c35941f7949e0b3429e85190202297409489f909c61c6432b88b713be07dc09385ef0a860d1c32386b30a5a172417041f794ba0b3452d8a4f0a3208bc02f8953016904a64fc87190652195c52d822f008e22dc1848375025212140bbc59f0ece285405a41298bf6277c52d89050a461d5c42a882082030b342038e7114c2293c1668a5b0a7a14642798bff1c3a08e46c68beb08da0c547488a5d1b4212e433d83ad1be612d40948a5719ae340472f83f1149e298428c82cd14b62974117853d0252295c72f8d0119ae12d46f982391b4212e42c883ad0cf60c5474881971ce213cc5ff83091c3a36345f5846d0cc611f44608983019e038429c8c7107520d844f78563042e117c46d882b13021654223816b02861cd408c8cbf092a150c0808cdf05fa02446ca837f1b5213e42e68e150f621e0473c85ad03ee1a5416b89df07a60d3c3ab81770d0507de5f5849714b629741178df31ce23874527855d11f6246c708879f03ee0c642b28ddd053202d433b43f19d7a0a5c0098143067627cc65f848f0752268405785f91992377446d8cdf018e0fc411e440794a21bcc2dd89710ce60a0a1f8ce8305ce24cc12d429786120d4427e829685af000c42e416b86120d440f241298a7a017c28c8a61059a296c52e822f096a37cc527867b0972368418a8e91008e065c2798bff0612387411c8d8d17d611b425b86570e32105c75e85590026050c094833b023217bc65f80af02d60eb414c82b107e60fc416b8407103e18620b5cddd02d631c407d8cc9092227cc2fc81011a020a7446d82e7047912465f580fb199211b40578cd5071a17144898893131a12422acca5d045e254c05a44918ab208f20b5c6570de612440b580b50d0d17165f58a4f129a0bf464285c511e513ce4918a5c8507294437985bb12e213cc14187f8871325c41c4456b803e23ca148cbeb0096293c44983bc82cf2fac4a6816705f90a0e0628283052114f628c8a4f14be297449c80b48a632fac2368c8d05ba059e64280bf02cd13fe300808689fb0ce419d81e4862b0e8c198831489d718844b044db914e1b22238c9df116e25bc48e85b30ca603344ad43eb8b6613dc46a88ef0fe50b3616683eb09d50f8606880e50eb2277c26d85cb08e20cfc1a089930c0217440d783e088e3255c4b78337070201bc2d9847089b71d6443b84da89d729843ac89df12de0cdc03785b30fd5136e07280d112de1e2c3e24471819a167a230c877145d02ae52b865709b61ae4055442b8cae0ca433a43eb94be293c52e8519127202d21c8cde7058d0e2637986068703039427542cd872210ac3ac89df071225bc527891d0ad61c9c31485430b6629441c08389149e0b3419c833b14ba293c28c86bc859b0b3452e438187d60cec2ff8a5d0cf60d4428c85130c6e06bc413838087d7295c09682db113a17bc52e8a57025a102c33d829714ae26cc09888070dbe085c350846087230e2452b840b067a23041f5824d08560b6c44e88c5118622dc3ac8a4f0722297415182a5124a277c52b812d081619ec098835109fa1dd436f8461890a167a215c389149e297452b840b14be09344b782cd06620ce419d86bd0f16256a166ca570816093414c82cd12d610ac0f785b30cba1fcc47c83610a7a1af2215c299060a10ac14c8a5708160fcc4b583ad059a1e2c3f489a90756085c2f38778885718dc05a424d867a23041f9423d9b2a1644214882b09fe16546ff824c83070c243ac89df12de209c11e80c5068a03b40c1826e882f23042384183826e24bc49486b70eb2277c32b81590e221c6c241842f07ba060a201c4c50fba1cb21c8c75913be25bc52886f308c2193c298834f098a15421c4c389118a230c3f54389949e1abc38089df0eb224742a185b30e4e0e24528419b93be1d6431488770fae10ac315819a8713297433d8389054a0a8c1a8818f124a17c21c4ca5d0a26209c28c896f0712256a1c0c309021a1b5411e42d789c60b5c1c0841687130eb41988387028e090413d83eb07020e241d983910806101c30c831b03211c065278a5f0e011c0e52886f30b76042c2ee470194ba02d449c85188d5f195c35788c108e2297c05a893914b90c560a383148dff00dc4e042f988ca0be20f2c1e5137d177652889710b7605fc4db424988a609242ee46fb94c622e41f783588c33017c0978619030d1b8e48980908bef034c6f34085810a17da36dcc8d0ac517ee52b89f90bf519463318a628c2b335c30a44d7873e117c26b819714a231bc23c8650818f117c28788db018d105645b84148c1f198c4d844f38c1e13ca26bc8a309ad1b66531833108460a5a320c64106fd1b56062834484f7090413d46d1915a13e2366c759133d1b164c4845d05791af630089388d7725bc232895a8c870c7c0d044d799ae337c32184d68d5f273c36c46ad920213fa355ce0705a6382234fc2e7064a0242320ccd70c82295a34ecd950ae1118607180d108c1185645186148d33228c48942cf859e))))) (q (q (q (ReplayFast.packedGroup 6 0x295c32b84510f9e16e446e80c302b102ae53089f9032a02ac1338a5b09c208744b783370d2216cc228852309e2118c1a2861d098a1caa133c5cb12ae0d04288426394c627c4176415994ae056438d8a2a84ab297c52e82490a31082e120830503f6082c1b6424f8b9609044ab833f132d092602b82410cca02d207ec0fd01d212fa11ec5b902b22372060c0c1061d08866ef8da10c06379c70089e30b360d941db88a1003203cc6f98dfa83eb1e742c981f50f0d087e164866a841b29840c78361039908266ff820194be37746f3874083ef1b1447240f3876e3844450807101e5022e6428267093e33ac676808b11421b2c2c741a59bce37cc1634191916e1c0a07bc67301ed062e7408e830d820dc4479418390fe296a0c0c5d5044905e64ed8a6e82e71fd4219888c82cf161c60a8c13017e08cc2c289d482c31964333814f918611120a3c27709f104a604d809d1229040623289b881cb200c11a829a817702ec24f40dd8602293c0238235007202d2066ccdf08f215ac45140cb82e605e2062cd9711c1030e376852e8177006c0398260814f297c0c281810589022e67680dd19d501ce0118021017501c605280a70b1d006e06080c30b1d006600c801b0175018652f830500c1019e52f834f0805018e53188b906b1018634b82c3132900c6018805794c6198c4d5403180e600c4528821e806301cc527805f0062297402b81ab035201c43a2806714ba01c41d3805700e61d140a381a9035600c445b8a4f00be19ec1a882490bb224ac23f89e104f6000452d880300c606140b281610336297c18281ff029e07c4030860b040e0e02033c67b06a209242ec892b13c209ec401808b14b600041d3814700be08141f0851300ce058c10d8185019a03140f884bf041a053a045ca5f127202d203fca5f0322207c0a7808b05a20b02038ca5d149e01fc0388a5f127202d2038c03100e211c203fc0710e4200c2038c07300ae293c02f8a5b0a32059c05a40678822122c2cf406388221de202bca4f14ba00c402b8a5f0a3224e405a405794ae0ca428c812900de1faa018c073149e298452e867b006206ac03f403191022974527803114be24e405a4031816a01cc440851300ce296c3ac8a57149e29740cb8beb08da24e40318637035e015c52d875913be00c4127872680af015c0c580fb11a631c4646824f190a19640c1405780e622040338a5b0eb2293c52e893900c606bc4b780d101ca377452b84171d7a12d42718d8b0e322fac23684ad19aa12dc2be8a61075a368470e8e710fda365434e80571b520cc41208df31cbe0ecc6ff8e150f620c343c084271cf210a47448597088e16b437584a51d0a39d4731879f1c2237ec6f388ad0dc2032a02bc88114ba018c0d780670a26296c3ac89df00ae31c42dd824f1239015e65f8881096a293c52e89391bba019c6c5869d17d611b42568cd514ae12dc2be80fb095e015c2c684270852165c7488d950aaa2ffc20b8ebd1b4238746808df3020208f430185d30caa01c20c5c4af00ae28ca072c9df0d821c341a7897c81a3039406884f08197174c323842101ea1912038c55d04c2125a031c07300ce144c5278a5d14b619ec53083ad054e0f541f1835103de018c4138355042e15cc48a406794ba2204527818b1102298452e83ad062a3a44527823914ae19ec6d0819700e6144c20b8ebd016a12d452b84e3149e248c5ff8df3045e12e41848e1d17d611b449c8353089e18dc6ee81ef00ce018c45382a707aa340465f807d06aa02bc10b838d106a236c41e826105ba234c038823d1b1a1cac065418b94be24e405a41779a022fac2368c8d11a6293c4cc861502db212c34a88f30941059e0d4892712a504066f985711bce37fc1bd822081c7062c39340c7939e0fbc282407f831e0d842ec4073859a05dc0808a4f059a296c29e851909e62ffc70e82391b1a2fac0cb8a5d1b4212e433d822f0b2237cc25a809700e6335c680807f014e02f407180d1091201ec1c48c8518e20894025832f093e135c6ca837f094623ec415858909f2173448d8de90b2a3854708837b0f621e7c18380c71d2205b44ab40c79d7a1ba203fca4f0a3201cc680853d020229741668a5b012e3af425a8df30472368425c8591032e22dc22584f317fe38744ef8d8d17d611b403f81a506760d0472f8e6f0a623a442b1845f018e236c6ee882b121e245c4538d950c2a059c63885b7082a28641a784d90ff60e720d2ca4f0a3229741668a5b045e017c4a980b482ef294437985bb12e219cc141416d9346072203fca4f0a3201cc52b8d0119ae14f40808a5d059a296c11780971d7a12d46f982391b4212e42c888b709e62ffc1848e1d13be36345f5846d00be255c74881770286049c2f78e5f197e150c057834707a628b446d882b13021654223807f1bba0a6415883f30556216c10484050812069440f83fb0bc2063203fcd8d1b422fac23680af145a236c4158e5f14b6297425c8a4f008e24fc6ff8e150f621e041bc86e90f3e38446fd8de706fe0b9c66f8cc901f62684638816d00fd05de5278a571a023af452d8df30cf612e42258e1d1b1a2fac236829702d639bc29882010ac6377472f80c680e70404527851914ba0b3452d822f061214f41948073090a05da039ca4f0a320b3429e810114ba296c1178d010e32195c04b8ebd0cf6) (ReplayFast.packedGroup 6 0x1843c781ed011219fc4ff88270fea2fac07e85b30de6362c638894d02423af408b4027816a195c52e80410cf6015c52f8299060a298449c841b083e04a45008111018e00c402b8a5f14ba24e40b0896f14c20444096840b1402107c20d84e30e32195c1d680410cf60a64182895b088a1fd4122891505ea07bc2d9831b00c203d40d5808909f6021c085802700ee06ec0d8807f03ce14ec0fb837102a20502063ca5b008e08bc11681a101fa08ec2ec831b00fe056432c87f5046a037406380d70bb60d0c0c781190772079c15a804282b3298409683ad030a062413881bb100e04f6114818e822f36846428c711a02377c65f82c90d5a36541108da900b61c3c05f8627115a0692088c0f717fe0e7c32b8a5d0062015c52f8939142e06042578a010252340420f841b09c61c646d08a61075a010433d8e1d05320c146ef8e9107be0e3446d8281085204f46d0803100ae297c52e89391a02195c07b8a17030201040cb8c7102c2321405588a30c7604446c58d951b522ffc1cf84af071a236c6ef86ad12de0f7c140842919aa28045f584e30e3229841d6867b1c3a0a641828e9112b611143fa8245122a07bc2d984f7025e37cc07a81cd0112048475e82c7022e379c03988ac822f36846ca8da91bbe0b1c08b8220827b296c6c684b9008e08bc0d080fd105608ec6f9831b197e24fc03f8cc90c760dfc6f382c71d7a0f441ed89f1018e0a5440484a7029a09c40c34121878e0af41ec41179bce1534456801b04c103d65308339042616d41aa82030d1603d2088ca5d0062015c52f86570082280433d8a61008e08b4085c305088a08d448a81ef01a903f6023814301f308d41a140f794ba00c402b8a5f053202b44fe8643048a296c4b7895a80c731c407d806281571474025406394022faa02ec6ed0dee03c2020c03114a225c4020805d111a21b202ec05d0062010445b8a510ff225c42dd888d10be032408783c111de1f2c2cf405d9c3a00c402088b70896297452887f912e21bcc637873d00ae3a4452f8ddf053202ac2bb888d022234044c58da101921e343cb89fd190a2ffc4a68a1711fe260c0b985470cfe3af425787310a1e056c46d8591105610a449f805d1cde397c03189e68157015c52f8299060a297431b80b480bb23c44c440418082230c46287ea808300c402089df14a21fe44b885bb0de61a2406488ff0cfe1d4446f40418062294407b80b51c3a297c020803100ae34046ef8a5d14a225c42a487f90b761bcc63788ff0cbe19840558299060a294441c864300b902ae5ff8df30156230c33340f78eee21b428d846510cd02ae39e8547095e1cc446d850f0cc63af4330865f1d221a2442f8da10502209c3c687970c2220ac2148c85127e253416380638c82379a02ec11114b60c2c2324041942e2942018c0310846015a01ec16513b100c602b8031007a0cf452e828b14a208144ef804112de237c2d985cb0a260cfc1a0833106a21804530805d0a32093a02ec05d087e066a02ec939035e06544138182808300f40188a5d051629442e5824114b6072402b89a309b900f602b8a5d0482297c182829900b900c601e804113be144c3ac803112de01bc0b18516806300f40208759006229841d1896f14ba172c02b83ab06c2085c03188c10d422184399406380ae176416d85130db207bc39585168083010403180570029018e52f830514c60a6452e824100bb1464304404180ae29841d180310752297c14c805d0b3a00f44b784250082090452e404194ba19ec1b081ad11821fd40ef86f500c6045c2a18a5f0fe6237c3a785130a2e19ec2ec82990082073c05281ef0ee213fc030406385320c142e784dc80c319ec1064041860a1b742eb81ef0fe60354020886a80bb00f402e8a510eb2144c4ef86f30b760c2c4bf846511bd017602e8a5f060a00f452886f30b760c2c4bf806100ba297c01e8a510de616ec185897f0062167419b874f0cfe0642030ca630df6018c4e788b90c1e1c8c0f783b10fe201843f9867301ee23dc21d84d914ba136c1e4405d94be00f4018805714c21094528897f0b761bcc2ce848102160854339813d065629841d185bb0b3a0ea43af8a20807b296c01e895714b901263ab893311b900f652d803d0b86297201ec05714b629442dd803114be167414c823712e21bcc184803d066e081c52e83a7057e010c02486730a92226c324823b038a0e3c142887107f2178402e865f0cc209e412e819d06ee22dc2ee81f103ce14ec090898b031a2324135890e80bb297c018859d032200f60188a5f0b3a0a6452885bb0de6296c1848a610746102c50983a912e20d8c339810b0dbe07dc52e80f9007a176412640318062108c02b403194ae195c12a89df14ba0a2c528820500ba1c6412082630156296c4b7823d0a26146412480b502b20eec2d98195104e296c28f80310a32295c38c84e313be05641dd85b30a2e1fac1a2852501da1d8c17881e9114e03f42b341959082132c44e83cf0fbe06ba0acc8c3118a1faa055c24f0a31017612a8a5d05162944102823f074e090452b826313be02b418f805d041602ac52b8a5d04160c7c05682550516294410285cb047e090413189df066217ac4da839514b613841ee81f3043a056418f80ad04821e2c4aa81fb05ca11cc31481ef0219056628181591082132c230819e82b3)) (q (ReplayFast.packedGroup 6 0x3af420f841b0cae138c52e867b13f2106414c830508963a4470e802d004e295c4fc8657083200c445489071cde29745f5846d0082065c4868c85191a234c257838d1a02236c6ef8a1718e202ac451863b1b421ab470e824300ca10a4094842b1d7a12dc66a844b1d2232fc449855d0c06379c72f89e6805b296c6c68047045e06846ca869d1cbe08ec18d807f11c2379c4f38e6f075a241c07e88b501121b9a014c0b500ae297449c8518804f140401380310052296c289802d0d76145a016c78f104e11942d983ba805302d428c80410612011c018805714c2018c2058a5d0cf6031c2ec803d005e335c013822f0a26011420d8ac9083e0bd418d807700ea00b43f5809d0ea21f6401486631d7a01b4129803505760d0c19d83b8806b00f466b803100ae297403180450836107c564822f06120bd402080470cf6031c2ec802714c20eb4289807700ea0c6c01687eb013a1d443ec80290cc63af4205802f00da2fac2368cbf015e08e425c8da10b2236344918bff1c3a34044ef8e911bba02342148841107a252c030821104b609845168e5f01c6236c638882b09d900be01a805101b600bc0e3406d94c2297418d804103b61e1c65f8239097200c41848047045e018c02b80771b421644013851300ea36344918bff1c3a34045f589df032e3a44053826504ae397c0718803072e31c44c4862906ba01b446d81751056260427640a794c204b420583ad06ae0d9c473880304ae0cb41b587088053009c018804114ba0c24023822f00c6015c33d803d008a2b2417a8a610a2601dc03a831b005a1fac3ec875113be08d43fa80d90d0e00e437986f7014e004c0a1833b0efa27cc01480ca814f08d401c80c714c20eb433d80d5011a1134420883f107a20ec29f889909260184132825702de1b5c401877112c2069c49b406194c204b420583570ee205ba016c0571592010452e8047045e018c33d80c70bb229842058309004e277c0f7865f0b66018411a808704a61a1c016852d038e07540e881d9065a039c04cc39704ad01de46188c50fd501d64b783bb0132256a022c02700ae0104023822f0a2619ec06385d914c204b42058309075a277c17f82f10c6e0d4c02289a50fbe07bc0a1877d099e201c4f78543042e09c413286ff00ea078412b837d10060e64103836711b900f601880570082018c6808beb08da065c52e8047045e248c5ff865701c2234c2578a610cf60c240138417197e17e446d85130252029c56482f5114e37cc50b8c71047212e46d0859108ca3af425b8e1d096a277c74882350d0e01dc01e8657004e277c2d984f70d4614b201ecd8d007a073c1a2882b08aa26042ca8ddd1b1a37cc23684af1b4232fc2df85f9199201ec46d829d10560b9c49f837f0411029e232867b14c208bc023830913be0bc41a9804503de050c2678807039e150c13287510776237c401825680c7146405a803100ae29746f9822f061234045f5846d14ae285c03184af071a236c01385130252119470e84171d7a195c0208047097208e433d84b513be298474882350d0e368414080771b1a20ac4c08595007a377449f8dff04020dfc31d8cbf199100f611a804701fa0a6c1a1823b100600f40f7895b0196056c48a40778a2611944ef80570eb201dc023896f088a256c3c787eb0cfe07bc07c40778d761ea438540758e56145a036c46d015e28b42fc884b11a623cc16e405585ce05b4048404586720cec0b540378852165a013c519004e231446187ea804f02d40208a5d0cf6015c0138a57018e17646808cd71b4203dc5ff839f14c20eb470e8a5f05320c146ef81971272106c20f807714b608e425c8047045e06842c8823b1be6229c18d842900fe029c4888cbf015e015452d80470476295c096840b028605f41a180370396076c0a9804504ae210c0f3405580aa145c4888beb11a6151c2ea82dd18e219fc2c3823304c216ec4b8857702fe1d2c0df898f130e05e202ac7311992337c0368a5b045e0104023867b0062015c06385d914c204b41d6830500aa01140218289032601d40828803040e07844c484eb06ce1efc1d484e5027901b646d885d00da0b9c356406d94b600c46808ddf14be3a4442e80f50082011c02b866307b6260c11a80dd00da0ea207ac2e71d7a0dfc1c840a780ae297403b8a5b1be6010425c8d8d004e295c6808da101ee2ffc1cf8e1d1bbe065c6428c8d11a612bc39888db105624fc053850114c201040188057197e065c1cf8c8d11a6377c11c8da109721644214804714ae340466b867b14be3a440a180fd0686198c0aa8ebd18e20b1c4a682911bce185430140a794be24e420f830514b6011c117823b0532106c0d0831b00fe29841d680a7030a200c044c26b04ad01de018807713ba134c222878f0c361db433340778a022fac0188057008229740138a5712de387407b8bff14be24e4680839f032e321464688d3095e1cc446d8ddf0a1e0a042148077014e362c20f841b05320c14748844512b609143c782f50cfe0c6c3fa80890de60f6c6388ebd129a045a063ca6106720d82053ca5f127229841d6881b083e106c096867b05320c1411681a10bb20c6c04483c5031e021c50280a7040e09c44c4881d06b5022653083ad100e27bc138807f030901de642803112de298402b80410cf6297c14c8305032e3a440a1844512b6) (q (ReplayFast.packedGroup 6 0x25cc0fe40078a02018c43680b51b4200c402b8041005200f44b88a5d004e018c0038051012e397c52d8df312462ffc70e82391b1a34045f5846d18e203ec25780350e62236c2138245008e0c244018257050e0a140eb858119ae12e475e84b50cf6112c0cb8e91105626042ca844700aa321420886670002176465f8cc919be0b9c6ca837f028e37fc70a87b10f02169437489a70f3e3a247088e791bf639bc6f3840b1bba00bc14c893905360abc15b832d0836107c0ed83b914da0d240e9405597d611b407d84af0e62236c4158e5f19ae3af402586151b2a36a445681471bfe38543d887810dd21e7c7088dfb1bd201d4450403d800e144c018802700c622dc01e87930f2a1f2433f88d50b662004477810e807b36840138a5d000e00c4031805114b637cc11c8d8d00ae01040148d0117d611b40cb88b700ca321464688d3095e00d439888db084e3a444ef84b5012e3af4184884f007a397c52d892317fe38745f5846d032e323446984af0e62236c66b84b9008e3634122823b04b6098465f8df30942368430a855b105636541bf855d1302051c45085951bfe37a422388b2807b37742148e5f12462ffc70e8cd70972112c415893f0b2e111c6ff8e150f621e042d286e9134e1e7c7448e111cf237ec7378de7007a277c4278a5b12462ffc70e8beb08da321464688d31b1a3af44788cbf021e33242dd85b919be31c403d805501160dfc2e68552807b0dfc42f85410c2900d6018802700c6001c0288a5b048a0ca405a8035007901464ef88b712de01bc3ac878f0cfe167c04f85b30c720f5c484404585ba234a003c0b51bbe00c4022896f14b608e46c68057008200a46808beb08da25c463880fb095e200c4168a5d14be0c1465f85f911b6109c2148cc91cbe12e4031824504ae075c4b3896d004e11dc14c8e910536077411a86630cbe198432b8ebd0f92335c70e86771b42337c20f8df310560b9c003893f06fe251a022c0b500c621b452f8041008a296c65f819717d611b40188027116e01946428c8d11a633240308cd719be377c11c8d8d00ae00a468080af0bf2236c213842914ba0c140318245008e08ec72f8e911c3a01445ff8df31b420154356837f1bfe379c2cd8dfb13c6111c3d8878100ee0edc70888fb1c0e3824426826104b601b203bc79f0dd218ba036c4a10abd0186031886d1b42297452d84b91bbe36340208d0117d611b452f8cbf015e195c02e81810bf2236c415893f0472109c2148c71060a018c122804704763214030804b043d01964c5896080bb1bcc3fa404580c600c401388b70f1e1e2433f805d1d7a273c3a480450fde0faa02ec05d00c61e3c01388b70f4e01dc72f806300621e2c70e8a5f14ba015c14c80411a022fac23681970f121e3c33f81b317fe038446984af004e22dc26a8c8500da31c402588a30952236c6ef8da105921ab465f84770f4e262448c806500b603146f3839b050210a42258e9113ce264446a851280bb37cc0188057008200a46808beb08da065c03187890f1e19fc52f829903662ffc07088d3095e009c45b84d5190a01b4638804b114612a446d8da11b1620ac6ef839b050210a472f878b1c3a11dc52e8e9100ba1e2419487ea80bb335c30a86ad1b2a37fc2cd8447010a1a3c03f8de7003211a43fa84c900b9021665f829080ff362c72f8ddf0d1e379c6fd89e301e622c203bcebd10c20112036c6f302e5018e28c80b50062015c02080291a022fac2368027116e219c4ac8225095e065c6388c850096228c25488db0736387452e8063012e3af425a8e9100da296c6c6822f1246109c5ff803d19ae18546ca84e90b1223840a385971be637fc70a87b105d2397c3c086e90f3e38446fd8de911f601d665f829080db22dc4b7895a80c714640138031116e01b403180b480db296c4b7895a80cb25bc45b8c15182602fc0b3858513b6187a003ce071c1203c4169800705961c2404c406394ba12e41178041008e08e40188057004e00a452f805117fe38741828ddf1a022fac23688b7032e3a4465f8df3015e25644338c8518e2089402585f90592236c032842900c600c401388b712de256a031cd8d04761a7472f8dff0b36111c6d0837f1bce278c3d8878100c2335c14888a1076e1e7c3748ebd0cc603944ad40619cbe387452f8df31bfe278c3d887811bf6166c2238c850062015c0208cbf004e00a40288bff0cf634045f5844b032e3a4432b812908563af44f38e6f075a03f4374881b0f3e03cc708805b1c0e3824426826080a3078c14c808513fa050c09382510525011633186748053009c52b83290052144c02282450a2a209c52d803d0169011652b8027065209cc3f5403d8612009c1948057007a2b2417a8129114e167c3b3856c807b28543b387ea806b146c3e4402d908e20e2014c519016a2fac2368041032e009c4868c85191a234c257838d0062015c52f82990052091468088db07be377c70e8a570cae27e409a83750b1e10641828329096e33542258e9105ea285c453812918e210ac0558ebd114618ec0328429005a36346ca869d1cbe32fc449855d094622b46f389e71cde242c367815f0fd500b619487890fd500a628c80b51bbe2fac2368041032e009c4868c85191a234c257838d0062015c52f80291a02236c1218a57142e31c405588a30c76019421481290856) (ReplayFast.packedGroup 6 0x1b0a029ca590822262c33189cf0e6623440af805280c333b415940359ce2298452d822f0622011c11d8e5f14b2001c641885917fe06042a28a530e3a387425c82391b1a340433189830a02134446084990cd202d43fa823518e22fac17782f508ae00e44a6801f063a37cc65f819911b63684004805702da024421386c30836035434e81930d7e05d447d8447023207d408188d8803329640038a5300ba294409e8a5114b2001c529805d12e2152431a85bb0de619cc4488d8d14b608e46808c8309ba2974117885917fe06042a28c6f129a137c0b388db084e260c5318e1d14be377c02a80350cbe198405a87eb0a2e02fc33288c31452107c20d8df3020a056c6d084e7131e1c9c4ed801880b7298c116822f062218dc0308a35016606a40944045929a24fc6d08d8d008a1b0c35f816f030e02bc223836f00b6063202eca5f14b6137406f8a59000e294c52e8a5f09ba01ac52d8411117205c4211849900b905c618886370169037e53180de80d729745308a5f14b6280c11884dd00d6298c2e88423106d01ae52c800714a61c742128a5b13ae271c528804700d61d8206fc0b5066901ae1c9825914a2011c52c83110fea02d411a85db0072037c2fa806a82db273c40289fa82c31fdc0c183270d7d04e652f889d043504965298659021901b62dd86f300d902ee5ff8cd70d7e02ec2fb410f903a298409885570213049422c40fb89b204241e440f381e6038a018c2e7021e00c417340d599ae03ec52b8c8314a604e41de40bf99ae295c6418a5118de06744a6869e8063024405f8030814f377434e86c31bba297c34080a701aa112206dca5108de18cc32d819f14a1006672f838b088e20ac3618e711cbe1a7434080ab0f620064429834b01fa036a055c16d1ce229840ba80ab0d7e038c23d8dfb02c21e8203ac46f00e900a60668536803f059c014801f02e106861b7818b065d05c634d88f2817f02fc45740fb990625340b880bf01f50336066869b081904b645b812c833f11bc27a419d8a8a320c5298a5118de137c4a6840c8337207446e415997fe25345f582910c960c940ac855c819b2ffc2a380cc82b32ffc449856b02b1002e258800a81bb03742584181830212c20cbc6c301231a6404841758d0202bc25a817481c71ec407140c19c3a20ac49f86810f620ba43c180c5011207e472f80c081e703cc3d04165949e2802061c6d11b1a23ec0b280c28287050c52f40e385d2038a0cac6c30155061621e8a52827b262c45b810481e703cc6fd40ab8da202ac0c384471bbe168c25a8184818702bc3d880ab1bf6111c09e80c2832705b41c5869d1c0e382416a82cf0c2906466d087b10d860ba435f8dfb0f42038a0c1c5df0bed0306060818282e718543c140c38186030406d40a981522b7c13e4063869e18fc03141198f62046442986b11d0a05ca0c4c83f10760a7c36341738b4e039c0b941878da21afc0b780af030d05d66ef86be809b0ab4026818882e705d40b981f8831f3a140bf416f9be605ba0c3c4470f62061a0c6c7b10232038a0c4c32101c723f42d3808903f201fc07180e6830b1a0404487b1030a07e20c3c8530186036e0be817901b50616429818382f201fa093c12714b10186006806081bb11b406e80f8830315141cf86da81333a2c04c40859d160212073ce8b01cd05fe74584a482fb3a2404241799d12039a0bbce651ce905d6748888e81133a4404441739d2211d2055c981015505be27780aa82db10a4055416b93021652014c0290951059e45184a881a7034c27c416581a637a2079c8ad1bd1011602280f282c70c240f240fb8b8e03ea0b0c6ab059505063968140825304a453141598ab605c2004c8a5001104ce0998a5c80a3014452c4045808a0a320a9c5f5136905465278910829b0a7c29a40d99ce2399473a8e8b0cf203620a3c7db118227343b941438ea21542026cdf300990506326850c808b011407c413f94c623043ed8436824f108c09340fb94a632140cb83be803711b407d84af005212a446d869d127e006c197413d8f42272c08c413989361572079c6e309be126c63880f28083297c2668040826b293c52c8500825b247c1374129831e123a093c14f12de142c37a867f06d21cdc28388c50cba184c45f4065916e0192090c78f12b504662b48896815f24840574117827204fa020ca5f0fb60102088c2410dc9043e387803080e701cc52b410b8a561592039c6710299016e02d88fa803701cc00d8560820b25c44b040fd8186169c2258e7081f311b40e140f789621cc207aca6313e20fbc16f400993d60022079c03105cd037606e80fa81cf3a4424e40e193be1d6407040e5918615d206cc4a501b1038e72f86b081c3294439385270e7d036604280d881bb12ec1e140db80fe07e206cc07f05c503566fd80710d7d01162a384bb0089030673180c0809b0ab4709804c8197170474340c5860e1692061c7810b4903063c08e7a815f380470b40ab9bfe1662053cdff1c2d027e256857a8017002c2bd40999d7615ba045cebb0a41022675e85bc810b3af42b7407f9d7a148203dc17714ad01de209845a80eb1bcc200406d814a0302031c83b0a950186009858280bb0fb4531405580ba2962028c657018501062d48a5e807b0ccc53040358af22962018c029053900be3568a5c805303ec23c40278dee)))) (q (q (ReplayFast.packedGroup 6 0x1b44b887590b6201a43e3406d826a002452a406994b2231c3f54061826a003400980b1088100ce0a5803280bb052c05985ec808f034426080ff008d016e15387d70c6d016652b80a300b1014e08b86291292061409b811d11b9013652b804d0a2e0ff2026c5170cd9011e07584f0808b294c31980d10699001e0038134806331c40188a50800f001c52c401990a60062021c0bd12fe01d201fc00914b2001c092401f92ea036a00cc17d0d62010a004ca590032002400f8a630cc61fc4233401f94b6297400c84dd12462b2414c80450032137452d8a5d05460a94564822f0612007c023839304ae00fc05a404594be00246ee8a5b14ba08bc18484b9016a0bc4453806900ed00fe11782f104d609a401f84530235007e52c800714a6002452883a5131600643fc85e301920a6452f851300d6199a004ca590032002453187f1070500265308a5b14ba006456482a505460a646f980450012295c02681531bba297c25a8a0117d62ffc20b8da1003d013600c829914be296452d8007008a002452b8a5312d213741538ac914ba08bc18480b50a2e0bc44538a5109c6144c38e87f913be1eac074806d08aa07a2004c0091221007e52c8a5b0472297425c85910716001c52984dd1c3a320c0c085451ce229846c68d011cbe111c00f8e5f14b2001c52984df009a196402d404d94b2001c26e8e1d14b608e452e84b90b220e2c22385451ce229846c68c831a0203dc46d882b127e1a043d888530b4e02240fc807f02f2039c0c586b1094205ca00fcc71129a007c46d882b127e1a043d888530b4e02240fc807f02f2039c0c5836f0d620cbc3c1400994c2102c52d801915920a8c1528a5d17d601340a9804514b2014c26e8a5b14ba08bc00c8ac9061202d4178829914be0f9400440539b420a6452f851317fe12d46ee8df314b2296c11c8a5d097216441c5851709ba38746c68e5f012a31c402a806b0cfd013600c829914be2964528851300aa145c030867e808b296c00c8ac914ba13741154043831e011201ac6570f31006e6388a59000e320c02580dd01f229445298d01003e14a400d401994b2001c529801914ae0134680801914b2001c6418a5b09ba0c2452e822f10722ffc0c0838d11b6363452b84b714a633540298c7114022fac0258545019a0b9c1798239084e12e402e8df3121a00d473884b502d602ac52c8a5b0032295c32b800714a6297426e805d061208bc41c890d006a014c52881471cbe39c46f98d0119062ffc0c0838d11b6363425b8cd518e228045f5804b0a8a033417382f31c3a02d46d08042815737746f984b5096e34041738d8d0d3a1a0452c8a5b1c3a12e40a38190809b298c24c832300e603d201aca5d1bbe297c26e801914ae296c11783091072014c52880351ce2298452c800714a6397c25b8d0119aa31c46418a0117d6012c5ff8545019a0b9c0c0838d11b6363434e804704760bcc11c84271c3a12e432b80b5046a368401c86c31be6066465f816f0d7e05d40c384471bf6062c026405d94b6297426e8309084618dc05a405b93be29644b885bb01ca1faa029ca590cae015200cca5b09ba0c2452e822f107212e402e805b003202d417a88a700d229440298ddd00ef12d452c8a5b0472001c52985171b4216446f9838b1b1a34046418bff030215144888beb18e2253400f88db012e10442258667068a1d9c3678029018101a652c8007027a294a02eca5900ba298c331813f0031017652c850117d6001c641807718e2012c52d806900ba037407c80b51ce2294c02d84dd0612387400c82391b1a340472f84c714ba12e442c8bff1be6368400f84b50b22236c415816b012a377465f80430cae00a406a86c301a623ec0ba80f28087296c0238cbf0476296411c84b90b22001c5f580f914a61c746c68d0106d208d406b80390572066402188d90122065204ac4471a0229640038a531906037407c804b003e236c4158e7114c224fc34087b101c6214c3d080fd1bf6022435f81f90d8601fc0d0817880ef296428b85130032015433f806b93be0402034ca590a2e144c00c8a5100aa19fc030ca5113be1fe44b882f90a91017605a8a610816016c52d84dd0612006426382f5019e002652c800714a6002405a8a5b0e3a198c1b4898314a2011c28081df00721a1c06b87db06461dbc33484d113a2145c2898a610312297402e8a5b14a2011c11d82b900860df404a81e704ca01a202ec1410aa2050c40187e5040e1fac342804306fa16cc097826500ee239202dc4dd14b608dc18480b505de00642118a6314b2198c09f404580fe07e2014ca59000e320c6388bff129a15145288a531a0200a200cca5f14ba017426e801900a6296c52e84dd045e297c1888019008e08ec72f8a59000e320c42c8bff0302151470e8a5300ba12e46ef82391b1a34045308e71006a016c4888beb1be632fc6d085f90b22236c4158045127e2964289851708ca298c20d841f1cbe1c74680857707fe01545148987131e335c33f862d02b61c9c4ed867d00c202aa022cc71129a0114387818b0332065c0c3402999ae00a2029ca59000e294c52d822f10b2014c22584111316397c6418bff0302151470e84b9062208e46c68d01122204f44688667016a2fac638810702ba0bd44a6801f1b42229c6f98cbf11b61644367882b19ae035431680c30a6e) (q (ReplayFast.packedGroup 6 0x13740168069000a006c0f481350846296c18f8241015a03043ac8a5912de0344010862503de01ac52a402194b61d6410c8a5314a21834369846f008a1bf437784ab0e3e1f3412f87d110a220fc25e401d94ba0c7c52d824114b229841d0821112de01e413f80b900be0a3c041850306b6253c0a2401b801e0a6452f809714a9002e26e813514ba37cc00e8023041e003c14c8ddd004234040308d8b00ae320c5ff854500160bac4fa838b14b6297c3ac80691b4223645298e1d000a296452a807f0116277c5f5863d12de01347388e5f00a6111c47981e90b46010c638801b065e1a0436187b100720062026c06f00e9003e52a8a5d026a13741208423011a2974120806514c20cc402b8a5908460e84108813509ba10d41d988a700c2296c0028021003a1d6428989df0112003c04489df00c2296c3ac8a5d00ca2984108833100ae294c0028021003a296405285170b3e16cc1f3855712de066a007c04d0aae01f4015896f01022074007858b0f7623744c485cf03d60c4c08a84c2809b294c38e8a5712d2013427181e908261fac0d1877b0965023652f86650169022652e84dd0846028c3ec808913be018452d85b912de0392044c06b0c6e02d203aca5308221faa032c0650169003e00786bd08a607fa032c4dd084604d452e80610482199452f8a5b14b2145c289806f12de02dc52a406194aa297426e842300c2015c5298a59011201a414c851300ea01940f5829914be0a8c004842314b2054c5308411083901d600480890532297c52c8a5d09ba0a8c02b8a53084601841a881ef00ea054c530806f0fd5022652e84dd026a108c1848637016901d652f8a5100ea024c03b834501650196528809300ee02ca02bc00714a9015632f8113100100be52a802e806f1a7401b404b874a1faa017ca590a2e144c004802f029e277c232893b0ccd011e52f8a59000e294c05e8411068900c652f81e9069e1d4c046402997fe001c6418c71009634045298029096e00c201cc97b141e1bc2017c02f14a6001c52a402f816a015c26e802f14be0a640b283050c6e2972017ca550132053c01788c50ccd00be003805701622fac07c846d09ba38746418a5f14b202644b780651ce229846d0814f1cbe340414c81651bbe277426981210366261c4c7867f17fe37cc47f80550e6619a437b8c710f5a20040788cd70052143c22f812311b63264140802f07161a0422387b1008e214c3d080391bf6021424f8088806b001c01a8a5280af295402b8a588133002452a407d94c2102c095807c800705dc0018e5f019605fa035c009021a04d2013c889004d010e00480a50085010604e80a100d5000e00180410131030643b85e4817f056409a405b80b61d6a05ec139001102de3668008816710e4004409b82f6002202cc09b00b102a60548a528163049c00440af81c20022033c067001100a601481348157036c0044097825a002204ac3bb0011024e1e68008811f1aa4004408b913a0022044c16114b902160c5815080ff147c0044077811e002203ac26d001101ce2bf80088073168c01c81790007000c0fc4069854e088a02eccbf14aa001c64182a88013002409a40038116000c03f401980060062023c00301c5010600180848077000c06c403980060222019c003035900ae001876a804b000c41b4017800621c200ac8c114c500464e78a62801b0e1c001ca55001a005c52d8a59000e294c0b28003062e0c1452f802713a21f6c33186691182134c14f84bc8007297426e8a59016a0c8c001800d002e053c52d400380060c7c13a80ee8007003400b8a5b13a613740068a590cc6001c529873303de005c52d832309a60ebc3fa87a31462298405a8a5d02ca09140498b13019e00442058003000e294c006801714b629641918a3114c20b642c5400380660054006801714b6137452c800714a6198c05a824501de1c7419184d3114e2c4c28984990b561ccc1d787f500061be4012802b0266085c43086850eaa185c07d81e88067077c52c8039036a0d4404381cc802b273c00a85e8802f00340b28a5500122964191851309a6005c49e87a710c2209a00bca55001a05944e98008802b298440e813102120d7a009cdf3096a1232006ca590026297c0068a570cde27c44e688c10c45004e09a8a590a32297421189390169004603987ea801b00345308a590029003e0078011049602da006ca5d084604d400683e90126295426e8009139e004c09a84dd084602d449c401394be1f6c3ac869312de02d40768636801b04d452e842309ba00ec52e824107420cc4211806914a223040068013002e0524267860514aa150c1dd8a5a801b04d402084230662102c52e813514b213743ed806914a201d4019800d07ee230410289cd0fc21a9c48e80470002031c08f8a53056e215c05a863709861a3452a4047848226fc30081cd090e021c1a78003021d01060048a548077297c49c80b4801b09041d988c1040a27341d0800d002202cc02e814b0cf602dc30289bf035e09c43728a5314b6121c1b9804f072a1c74353834f027604bc4a78046806701a4528807514ba108c4608a59026a08144e687db04820e8420583310e260a9414c83b50c0a1b9452d8395135e1f843538543099e0d4430080330076043c52a86630082218411a810d007101d652c809714a901b6123835080d3) (ReplayFast.packedGroup 5 0x108c00c83b5035e02d200cc00714a6296452f871d00122c2c444888308ba023c0008a610036102c1988a5100ee25d4055834f03d216ec2a488dd009205a43188635125a04c4218840f025e06f40e08443106a153a000c4dd0482108c09a80010cca02d2000ca5f000229440398a548003002c1c2801d14aa00640008a5314b210443f540199a02006c00583b5026a137421a8bff003a320c0c085450bea108c0a585d90052236c00281490c02021c0cc816314b61af452f801708ba294c4c58a590e3a006452a8cbf01222534638815502ae003c46680a900621f6402540198846002c0a4813509ba1af452f8e1d00360ed40b18d8b003a10d40a58da10d86377401186bf002634045ff839f1906060404f82eb096a00cc7378df3084e1a7401b86810f620ba422580c51cbe0062014ccbf0bf1008e0058149026a137421186bd14b201c428b804714a9008600d84230b1600ca00ec00714a9002e005800714a9002e00d802114c20cc400e8a5f0846297408883950b42002c0f784cf0a860394333400b88460084530833114aa2974088839514b2294c00e8a5f0b4200b452a801d00fe2fac07c8a5f00121d640108a610662006c2d0842314ba04441ca8a5904821374641840b1bba34044da800b1b16397c02a80531b4200a40118db500e225ec2c7834f1022022c265826500d20f2a016ca51015601dc3798067015d00a602087ea8047295426e8e1d096a37cc02e8cbf037217e446d84270716111c5ff8e7114c231c4014869d0d021ec442980fd0d861afc009803b00320c641b780850215000e2d380028043295452c801d14be0024289806f12de02dc28b401d94ba090409a842309ba199405a401b8036294c0038a548037295400d813509ba108c52e8241076602d41788069005a296200dca5914ae008428b851300361f643d5401b94b20084004802714ae008c4f489f7003600744c38949006a014424182fb0a12025200eca590042297418f851314ae008c57488a70a2e25a432b89f914c20cc4209801d0e2e1d941a7842d042e013c09784210c8e1d8c3d540238042007452e8a5914ae1c5c52a80090cae009c01c88a7063e138c02c82a10a2e1ad41a28833004617ca01cca5d14b2108c52a84dd048204d41d98069016a0bc4016ca5712d200fa011c4890346053200dca5d0482108c00d402194ba297c2118241026a137433280b4803b001c52a401b94b204d428c80b50cc9003e52c8a550de6297c265808f0f720d1428b400b826a01b421a4005801e01a414c800501162952002c13508462974120806114b6003c15282a30016015c14c8a5f0eb20c7c05680c1003a))) (q (ReplayFast.packedGroup 4 0x16c05a40038032006c211800900d22954003813509ba10d45ff8545000a21744cc8003084604d426e82410cca02d2001ca5f0002362c184805b016900060058135001201a400d800114c2102c211833114aa137421a80071b421b0c02e8cbf1a022ffc2a281b90bf2236c213800d1c3a005c00e87ed005637cc52c8a5f1bba029c25a87d9006e1ec417480030bea00f409788010fd5000e52f84b51bba04d4004806900360004530840b08460cc452a84dd086a001c52980191b42335c3d18beb1c3a320c00b801d197e0fd47388df31a02294463784df001e02fc05d858f1142004c2b288fd0632000a00cc135001201a400d800114c2102c211833114aa137412083b3114e00343f6802500560fd40058a59036e138c027803d0a2e085c35e85f514be29441a287e30de616bc352400994aa006c0008a610662108c00480170532297c00583b514a2296428986f3015d002626e8241084604d400486650169002600e845d000e294c00480190136007c22e8019003a026c52f800714a6002400d800114c2102c198800b084629641da814b00660084013803d040e1c74244812f085e14cc221898f00c5007e00f8a50803b11740038a5300120004530801b0662002c2118a5900ee0ed40a580330042084c103855712de17f200cc4dd0016) (q (ReplayFast.packedGroup 1 0xe3288001805e297421181350482137400086650169000600c8135001201a42118a5509ba10d40038c830f462ffc0018a0d00f6297c0008d8b0612) (ReplayFast.packedGroup 0 0x14b2001c52a8003000a0004113400780020052002c0010021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000804000000004008800000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000804000000004008800000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000804000000004008800000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 155, 159, 170, 206, 215, 229, 235, 250] 0x400082000804000000004008800000000000010084000000410000000000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
