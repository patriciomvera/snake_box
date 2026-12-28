import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x72064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1111d3)) (.fork (leaf 0xd219c31827) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x122894)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc758e3)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1101f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf617c2d853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x1021842f821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd7da8248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb8569236)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa34c62855)) (.fork (leaf 0xde19c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121812)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61bc3686b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x87)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0xe21b42682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233464851)) (.fork (leaf 0x10218428821) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21642a819) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xce595242)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b23542c855)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbf57723a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12d8aa)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1151d3)) (.fork (leaf 0xde1a433847) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf616c2984b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x10a16f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a3144684d)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12789e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1be17c2d84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba35469855)) (.fork (leaf 0xde19c31847) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c436869) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf617c2e85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x10aa13) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x141852))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x124818)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b8a6)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1111e9)) (.fork (leaf 0x1021f43d875) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433863) (leaf 0x134838))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1121ef)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x6704e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf7de825a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21642b819) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1141d3)) (.fork (leaf 0xee1bc34867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213425845) (leaf 0x120810)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb4d62234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba14426845) (leaf 0x121892)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61b435863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1a233c668cb)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1121df)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc33863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1131a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12a824)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69857)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722d41c835)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12b826)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xced96242)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b235c2c857)) (.fork (leaf 0x1111a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6604c)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf75e725a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeadce252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be344678cb)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021842c821) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1b21642a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14620c11803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a233c66891)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ba1742d84d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x10e1a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d82a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcbd9031e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668c5)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xd619c31823) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf45e1258)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61742d84b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x124898)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb7d68236)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6388f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4e821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1298a2)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd219c31847) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf85e925a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2534560894a893727ec40d8ab31031124e72e82ed1cbd122e24589f489231c8c39082c488ef21f423b448f939a277a245c629153218aa234c9f908d21d2415c84879372284223cc71f0e3a0b12232c46513e511de43d82c4838f071c4fb446993f21d44554874a88cf214c42a8a1088cb184454c860e88c7235c47089ff08c30e6c213445f8fb62694490445d8936299c24e445985da149a22ac2ad050511464fb813d09aa0c72224c9f913761d22223c13d092910e60f98282885b2964141442987fa0fe41634425838227da20cc85710a20b221f3c61513e50f8630c89f287b703cc07a82c68797296c39643c9886a27ca1e2c9fb13e60efc21f82c305a20d121e1c3a7074a0b0a1dfc9f3087e0dde03e80c686e30dc41bb82c6877b39f474643218642337a1ddc32119b90ee61908cda876f0c8466c43b58642335a179c2f317e90ece1798bf287130bcc5f8438785e62fba1c1c2f317d90c061808be686ff0c045f2437d86022f8a1bdc30117c10dd61808bde860b0c145e44373860a2f1a1b6c30517890dae1828bc286d30c145e0436780162ee218dc31b16cd0d9618d8b6486c70c6c5b1435f86362d8217ec2fd168d0c1e1838b3686b30c1c59a430b86162ca217cc30b164d0bd658c82f505f22c2a1abc2f5160d0d564f6867486a31f7c500433993561734396403d93e600f40634337875e0b0a19ac6470c922842199c0e913e90c86669800119a90c760de89f6861b242448582c4811b2cfc5a085cf011a27fa052c5dd014a27e2182cbbd05b22efa180cbdb17ba04fe4fb813f14050bee5e58a4717990bde5fb816917f10bce5f482e117d50bc65d48ba716fa29045bf400b96d6002c18a831b17460bc45ab8b6716ee002c18d82fd17460bc45d28b8b171a2df45bf8b7316ca0c745aa42f1972a2e4c5a68a3d169d002e190833306362da418a8b5b061a2d2c1838b3d060a0bcc17b82fb06020bc40058e8b1d122b32005c00b15b50bc61788ae886030c0457942fb85f62c0217bc2f716210bce1798b20860b0c14597433396d62dea190c31b062a0bf45c78b9116fa2dfc5b58b7716ce2d6418ecb47167e28d45a042f585ea2bd41658af685eb0bd457c431b96ba0b745af431585fa0c345a442fd862a0c6c17e82f905ea2c6c58e8b1516122c2c5828af9031e2bda18dc30b16550c561838b38861b0c34185830516590c361838b3a86172c8c0018b24860f2cc41668b32860b0bcc17e8b1e85e70bdc1798b0e85ef0bec17b8afe85f70c0417d8af086030c041828e891d0e2b2a182c00b15b10c061788ae685fb0bcc17c8b0c85e70bdc1798afc85ef0bec17b8aee85f70bec17e8e871d0a2b2217ec00b15ad0bee1788ae485f30bcc17a8afa85e70bdc1798aec85ef0bdc17c8e851d062b1a17cc00b15a90bde1788ae285eb0bcc57582f505ee3a0473f8ac285ef002c56842f585e22b7a179c2f305ea3a0c7408ac485eb002c56942f395c20bc64f78adc801727ac567400980122a1c00542ef80122a1400542ed80122a0c00542eb80122a0400542e3801229f400540078012297c0054005800a288400342e1800a287c00342dd800a28740034003800a286c00340018002286400142d98002285c00142cd8002285400142cb8002284c00142c993e227b450642c793de27ac50542c593da27c450442c393d627bc50342c18016278c00442bf93b6002a15dc9d900150ae64e3800a856f271400542a99306002a150c7f5000d0a763f9800685331fc4003428f8f96000a142c7c9000509e63e3800284c71f1400142618f86000a12ec699000d08ee34a8006844b1a4400342198d1e001a109c6610005084632e80028403196400141f18bc6001a0f5c5bb000507662dc8002837716dc00141b98b66000a0dbc575000506ce2b88002836315bc00141a98ada000a0d2c56b0005063e2b48002831b001c2b38004830f001c2b28004830b001c2b180048307001c2b080048303001c2af800482ff001c2ae800482fb000c2ad800082f7000c2ac800082f3000c2aa800082d7000c2a9800082cf000c2a8800082cb152400441638a8e00220aac5450011054e2a1800882a31504004414f8a7e00220a6c53d0011052e29280088293148c00441478a4200220a2c51f0011050e28e8008828313bc004411f89da002208ec4690011046e23380088233118c004411788c2002208ac45f0011044e17e800482030bec00240ff85f20012071c2f70009037617a800481b70bcc00240d785e20012069c2ef0009030e176800481830bac00240bf8596000205ec2c5000102e61608000816f0afc00040b5856e0022059c155000902c60a98004815f054400240ad829e0012055c14d000902a60a58004814f0524002409b828e001204ac1450009022e0a1800480e3047c000406d82320002035c0b9000901a605b800480cf02d4002406581660012031c0af00090186056800480bf02ac002405d8152001202dc0a700090166036800480af01ac002405580d20012029c0630009012e02f8004808b0174002402780b60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x123a25ac2cd096910e614484388c9f0fbc53383f080ff0b3404e83a103f601fa326c05d00d20fb2324c3f314760fb20cec19b148a067205dc2dd0175125624a8a028c8f1d3c4fc46358e9a27e2003c0070f810f3e1e789fe8c6700043e6463192462802065c0cb13e5184630889f28c27184c4f945e985ba17a2167c001059d18be17188fa8c5b208c4fd462b904227ea090c2d902410f361e689fe87a30f444ff43d387a627fa1ebc3d713fd11ae171846a87ab0f544ff4629859a01ca062c0c513e5033e06789f2818f031c4f940c9819227ca066c0cd13e50d161a289fa80530b2c01441c3838627da1a1c34313f50bfe00282fe89e3125c501449f893e280a24ec49d1405055e170815685d70bac27841bf837e27da037c00300dd189e16c8664848f091c4fc4249849227e2122c24513f10af600382bc8497092c4fc434d869a27ea1a5c34b13f50d1e1a389fa8c4724945004621924e280230fc9291401187640d89fa8c370bbc4eb4619903e27ea30bc993140918564cb8a048c1f263c502460d923e2802305c999140918264ca8a048c0f264450240e781ce27d2072c0e513e9181631789f48b7f0b342df46038c6627d22f3c62913e9179631889f4894318ac4fa436d8c5a27d21b1c4a1094e283a185c36d06c62ec45d98ba9174e0bc42f2836317620bc45d38ba9176618fc5ca8b9917062dac18545e593e603ec5c98b9917062dac185436386c617942f3836316d60c2c5c28b6d06be164c044835905f216a41ab8b03144e2c122f3c36316fe2e0c5b5830a8bcb2df45c18b6b061514866cb85211b310bf65018515140604f417e445f88be2802075c0eb13e916a62d48b1686cb0d9472945e386ca39421b1c363173d02260448b428b27164c5a8405993f600dc02c83468bc327e405082b30485177e40e89fa8bbb07ec2e745d592aa256424345d18fb6227a1bccd4706f235222e7c2cd074e01fa2e2cc7d0eba31fa2decd97117a36622ddcc7d0ec631fa06dc9fb068a036c1a343c3878610c421345b999720aac65b45b79916323463e8c7f18e2297463445b59a8e21646a445b3918e28422d8c0a3013e16be3a489f886930d244fd45ad818e27ca1e4c34d144a0d2201ec3c9007916764fc85150132090a028c0510b3a27d22d5c95d0af915ee4ff842913fe0e6c21783d6838b07144fb45618a2a090a224c9f90bb61122158c6a50d560b12155c2ab056227e43dd89f486cf04ac1498198860b105c45e89fe86031ae435d82c485fb13742b042fb859615ea179c9fb0ff2256c411407180e202fc16140ef93ea0ccc51d80ee811b0fec1fb8a0e80170bec2d582f306020c1c5ec830500162dac0468b7306ce0bc45c3400b86ce0bc417e8b8b1742002c5dd45ab85ee300a17dcc15182616ac17d8c048b570c1c5ea837f07660dce17b8c00860f0dcc2d5836317420c1c17e8b8c8b572edc1b18b9d17262e545da8ba914862e9a1b1c30717122dac185c2f516dd0c1e17a808d16e90bd61b185ab0b5a0c1c18585a905e916b60448b448b57164c5a945a98b5227d4589859d162916a658980511629169e6628007198d169667f80051a01168e68685a31a1a0c4468745a393f61ff468745a18b4227d46e4845b1b8d16866e388ed1b91167e2cf8a011c4e25a4712459f93f638942668e2686cb280472785051c990c6e73682ef1cdd0c5673a80091ced0bf60468b790636164c18a8b56811b0d94046808905f902362c98b5481132cfc04689f301122d022cdccf314060ba46784243848627e22ccc133039607122cbc9f7039e010c212427398fa09cc63f4593969a028c5a74591974e2ea4329864f059107066a08d551aae351c6a48d3b14e234c203fc07f00e506f64ff839d05a20f5a04ac9f7037a02540e0458d85920b74163458b940a269c38589968aff1d643ab84188aef216c2bb457d929e2adc4a445798b8e1cb22bbc85f059115d62f6857f0af515ce43c85c30b7d15c62f585ed05890e5e1cb885913f515be70584a51c1915b650089251562249a2b5c89513fd097e1cc838f058d096e4fc824b04860264163825f04b6283a09ac9f90a2a04d42a0c9f90a8215a604c82c6826b27e409a85428acf365c6cc80a5119627fa1d5ca05131e2ae44cb433787560cda126c24d13f115962828a008ac70fa406983ee8ac30b9c24a455f91fe2404162455d8ff210d44fd450593521414502455b93ea18b40f885598c720b220fbc1f503ee0b0a2abc61713e5155651b82348aa7057c2a8c1290396067a2a7c253025208da2a6c1f700e5152e40188050589014602889f6898b130c2628a0e8a9300140a5814905fd07c64fa862d03e218a22a3c89713fd15164908a008a87094c12545418486092404d853f84aa0b1a29ec087018d149e46488cd059114964ad87ff1291126624f8a4b0931148e32a86571421148646188c10591147e52481c28a3b1da450844fd8832207a27cc7ff103513de6188c4689df31f412c8c7e89db2a3431940ed81da27d2275c6370831121e4da848689d327dc0e38a4b0849139e336866489cb38e41758e3a814b365c1ff8d988147028c05289f489c735ac6bf44df9ba60b8c6ea44d39cb2134a074c9f5055a03a2267c4cf13f513663a889f88927124c73144d389263982267c837105e2072260c7dd140112d62f585be8963) (ReplayFast.packedGroup 6 0x280447e895b0ce2117a30bc6091582185a3d5c7ab14050bce4fd87db05e51ede01982c68f672ea45d38107021a0b1a3d8c62705891eae17284988f53077c17547a39b1e368a03ac0750c511e4667082d719c51e1602686f28f030ac44a4477d9be6380c7084305860a0b1a3bdce2f09c238c23bcc75905911dde1578a0e8ed3316c63847658bbe2ab430c423b8a8a08ec30f47638c062a541b6475f93fe1f6c4d885468bb327ec2c389670c3916fe2ec85be8ebb27d415680ea8bc327e428a813d0bc11d6e4fa82a701c90f9e431886114210d464f986370b8e0f9a16bc35105ae27fa124c96b12aa2542123c247149209223aac50f0a2e183a3a9c0a3013a179a3a8c2e911660fa23a7c96b12ae25423a6c2b714211b6e06d86e70335044620c87650db5043e088810f141d1d2e2c082fa8e9315340fb82c300da08ba3a1c9f904a604c437b473b814602842f34739805a14f2395c2c303ee1caa23ac90d140a11d45014735824e04e4090454d875e1532395c12702b20482394c9f904aa026412347199402187c31087d70ce20b2214cc62105321512387c7d30c651c0e354878c8e0307540ed84288dff269c30346fd839e1bee01b819c8df328dc1ea46f793f2092c51f824c8a3f27dc28f84248a0b140c28286068a7b27cc149853c8deb0a7c15a8a0e859f0b4416746f3805a057401446f185ca0b3a106c20d04160b0a377c9f3052601ec06346ed8396073c21446eb88e611c41614197832e293c0cc46e983421b9e0e581cf058d1b9635489610af91b8e40988170a89126624c8a028a9b027c03d854c8a0b141450045ab8d5216aa370c293024e066236fca05134a23f43034443888623644ff46dd920a241c16246db88ce1d7c20c46d9920a1b5e3f386328da7368c6d280a51b161b466b68d76819f27cc0678a3301911b3e6f68dfe876f378c6df83b68d9b366c6d646cb9ae63632360cd731b0d1ade6a68d628d6b0d6469b46b39a4234da2d3cd211a79168e2d385a28ccf320c64b466599063272331c58d18d9198662b8c6c8cbf315c63943838706311a17bc2f7184519766048c228cb70bdc60e45b9981230722d2c5a50cce36722d2c59b0cca36222cdc59b0cc635d22cdc3b50cc235921dac37b0b72353a1bdc3590b4a34e21acc59b06b20dec1da8ce88b37166c69143598cb20d6432f8cae8cb3195c32e8c988caf195432d8c848cab163432c8c6e8b1b163432b8c588b1b0e0c32a8c4887070dd41c18c3286eb0bdc1ba8c1e85ef0da417b8c0a80e70b3403e820500e50e3e1cc885d10ca0e3c2c6467b91ea22122cfc97f0fc513964e1867a877b274c4e0437f93a624ea17ac2f506fd0be617a8b9905f2167c5d7436985ea0da41de8b9a86cb13941b2467589ca19d2335c66b0ce91ac67048e168d5f381c70b46ad9c123852353ce071c291a8e6f48df88d4337a46fb469f9b6e0eea34ecd951b511a6e6c98da88d3336546d346979b26369a34acd6b1b011a4e6a18d588d2335146ac468f9a86356a346cd451ab51a2e1c48d2c8643328c1904689994a0c82343cc7b191d1a1663c8c8e8d0731ec648467f989e318a005c00b187d0ece0058c3c86ff2e641b442f586fe0bd45b8437f96da2e1218ace6506290dce7328e68860f0c1c6134357860e3092005c307001630a2185c35718190c1e33f837307660dfc185830717ad19fe1ab8c108cef0d5c60743159cce0c52249ce5b09250d9672583648ceb39241b245e39c8e178a336ce450bc5139671184e48cd7388427245a99c3e16a22d0ce1d0b51164e70d8592877737141dd43b99b860ee226fcdc109be16846e644df89be3762333cd850ccb35c4331cd610cc3352c2dccd350b4b166c68f438999de0e221c3cced070d0df6675837c8b47339c1bd459b876a168c2d28ce50b3633d22d2c5a51a05168e2d18d10864332d4190436b99660daa1afccb106bd169e6568358876b197c1da85a7195616e465d45a78b4e332232fcc950cbb320432dcc6b0cb3315432bcc450cab30bc1c1cc1b06eb0bdc6034369975a0be217bc59f05ee0e0c1ba8bcf17560da217bc2f717f5167e5cb83bd96da2e02044cb0501110c6e5818088862b0ef418a831b1ce50c5618a8e7a877b0ef42cf831b1ce1167e18a8e7889cb139471b859f1c5913962728e408b5316a471a859f1c5516a62728e3e8b27164c719859f1c51164e2728e3c87770eec2d08dd08777137c6ee43b9877216846e743b989be376a1dbc3b70b42372a1dbc4df1bad0e261c483b70b3633f21dbc5a51a150e262d18d18870f0e1c1c4859b19f50e262d28d08870f168c68b437d86fa0e1c2cd8cf8870f1694683437d8b4634521bdc37b06fa166c67b437d8b4a34121bdc5a31a250c86190837b0b72330a1bdc5a719a10dae1dd836b0b7233021b5c5a7199d0d7e1dc835f0b7232fa1afc5a719990d661db83590b7232f21acc5a719950d5e1ab838906162f4c1be435785ee2ffa17cc2f9070e0dec1b58bd085f30bdc5fe408986be164c044835905f20d5c2d445b3920e19bc3898626886f36f421b8dba88b723b422d89f48acf365c6cc85670b650bbe17789c913ad194e166807b00e515ce16685728ca30b342f585728aab094c09485550a9d15d6165857489cf0b64273454d859a15322a1c9f90262150a247c2cd00fa0e8403940098012))) (q (ReplayFast.packedGroup 6 0x30b2074c9f5009e03a2123c24713f124f6032806b0465018e0318067046503f6010801f17522e9c3d980fd13e622044fa486f9bd637bc70286b10cd6124c42384d30cda21bc2d0493b8f5a27d21cbcd47072e352249bc55f0faa18ca1c9cd491a8e0e4c494c5b513f5249e6a38a711a911b3636683b6924b1fe4405895092470684514819e819b03344f947fd8ce625742a2431186221ff44fd492181fe0b1a3bec9f918ce17146388c8681f727cc5bf80fa8b331a2c64f869306d6138c1c386971a5210dc69f86a11aaa1a9c6b4866b1af6124c6c788471b46134c6d9866d07721684454877c8a7f16644fb449d84a614fa06bc49501ae127239cc9f308621ce44f9491f98fa31fc2dd876d142116de64685b718ce31c223ec47d08fe0fa248ec0290585246e3f8876b059124662558a0e922f049c0d1477398fa1dcc63f43478516066a0f6c9fb069229841a341e983d207b45074913813a18a202cc0db00b20b1a488ce111b66380c1dc890f915237ca483c9a5120d243650184d5092918362568a02898304ac30642d785ae13044fd490793fe10fc04383d291f323e450049038f26173430848fb904e000c16348f98c622a7430f48f78006102416348f580720662479c13909290f2606e80ff079123c64fb81c314560712477c127052608ba40eca01058a1b7440e48ed8556191a470c2b306390cce199805d01c923766988d511aa623662da8d1d0d6507be4fd803909920d12064c0c700c603220f3cc2b185a079c0f782c6919f115c37cc0a107d106f61ce82d10df206f22acc6370ab1232e0cc80a9033523164fa836d15261792461c22f015608ca07bc0f701f2283a460c39d05ca0b3a45fc113058d03ee178836901f62e4a45ec5350dbd0f364ff83cd14e60f3a45dc503079d22e64fb81330396070a45ac2e1059122ce53784608e1f1b74387477b91a6237c508469f85ae27ea2c9c4c110b618ca185c589183227dc60281d30616308461a4437886e1a7a1dbc77b086e0eda18dc31b0b25137e21b84de8cef162433b45a38886168a1acc589088602241ac8d3c86fb110c1be46578b12022432b8c9c870f110c1c3468b88861a2a1abc58906ad22c62c4830a85ef02242c482f6860f1624183459b8112110c2c4859b1b0d0dee2c4844301120dea35ac0890b12110c35a46638b12022433146558b12022432a43b58112162422183b51ac5196e04485890cb519662c480890cb122be04485890cae325a1c1c58901120e0a1bac58901120dd21b4c58901120da2178c58901120bc22c6c58901121634639467f801619fa335c31b0cd50d9618d83648ceb0c6c33a45a9863616a22d0c31b0b411a8e3bd86a28d431dec35043b9886e0ee21ddc4371b720eea456c77b1bc922a63bd8de68be317c42f982c4914f237c30d413b82760482450c2a70871227e161833705ca0fa20b6c16d02e20b0a44eca03027a092a3e8c9ff058a22643e88546913713bc645477592aa256450847738eea1dcc16442e985d2280a066c0cd1446032a44cc87710f20b121c7cd47071e3522205cc7d04e231fa201c4030816283a44bc309061e0b0a44aca050e3626ec30747558eaa1454442c71b13f122065d4863f174d0be64ff8d6f014a0be2438c9f90a2a04f4122486f9c2637f4700486d9c16209c706486b8102095411b486993e600e421f853c90c727dc152813d03890826385871113f20824152828286f30de469d8d1b1a491186218846090bf124c33684d3108d216e3fb87fb058921664b0878090a314ec29a83aa885b10b429d83aa909f05f40b584790a6a28123f2c4af14051ef6225839b07d11e464ad89508767049c11b400b8b120ecc00581d3182d002e1ab800a8ef7377c23a8de08b132f2c0958bcc8637280c3bd89f681131e4404487e513e6162418d479193f60c6c01f808888871e443de89fa886f36f46dd884b086e110c4fd484b888227ca423ce6b062920de02e805b019520d64ff85cb119a15aa419c1eb0376179a413c937126a0b22411c17302ea2522410c0a30bb60fb2270c4e109aa254240fc2df07f2192207dcba901f62e9a40ec7d30a89206e173844b07e5185e50289bb0c2d20664dd851707e5205e31d863d142120464fa86370ba6180a2adc9f50592163c2ad480f93ea18dc2e98604805700ac0208028901b175c25a400993720022405c9691401119e3cc879f08cd20264fb804d13ee137409e817106390b4e50082d305a215144ad89fa88832024470844113f5202646e89fe900f00c4014464393ea176c2454075812601d2320c6430c822842058c495093a0b7c05882c68feb27ec20c82c90fae18b23f9c9b70011080e187830904051fc663e876718fd0be66bb82f59b16367a178c2f505e20be23f7c0830dcd1fb608482bc8fd70c3c18487be8fd30cbc19881988fcb0c6c01d80888fc7349469d40538196031c3268053058d1f7e70589371c191f760658053018d074e61581d31859103e6cb840f1b311f3e6f78e008f9b31c43e5cc5318b51f2648487c28ed731f43b58c7e8a4f365c2938d988c6b042416342198c6a08642d7400992de00223e3c02d0f7d1f1650088fd0fb6256c11d47c38fa218ca3e0c4e113ed0c4e18c83130585080e101820505851efe0fc81fb05851ef667084c119c5146628c8a02888736ec2218dbc8f77) (q (ReplayFast.packedGroup 6 0x110e3808846876f2704380859886eb288c5b58374811327045b58a2313860edc22180890b1216946d6486f8e0221ba35bc9c10d6d0d665118b6b13860d6232bcb6b1446195a34ac9c10d29138e4e084e285ef2dac17b459b93822dac51189c30b351ad65b58a230d69198e5b58a230cc519565b58a230ca9196e5b5865a8cb32dac5118658915f2dac51188ae87072dac511838285e32dac17844f7944613da2c6ca2316d6163233fca230cfd002e511800b189e3192249c7010925134e38084d294e727046b34a7194463132537ca23189529b64e08d6894d3024c03b862894cf152c34f475f91ae1d7a532c9f50f5a1564531c4ed0c091de63ab8778876b00c4014437b944627045b5837b0d6e289c1da485f8e0219d442f4a6189de319a52fc9d305ba209a318c12b0c622af42604a5d9912314c33049d59496275252dc12b133d29563ac89e294a325743548948949b1d040cd48f592b627ec3a0895d11e9292e4d2808713fd291e4e984f084af145412b4a438cde1a8a520c269141d1996332835e947b175c26c4a3b940a269c4bd4a3992b623f44a44a3781561bda51ac609157e271a519c04500aa13a2490c06900ae2482518c9f9027a1bda516c0af046d28ae47e8790825f04bc0918120910b143c28a88851409289e69889268e03280c72a85171cad16de63b85b683af1c040eb808c84e3028c04b860284db09c413682c6944b05844fb4a23988207fc621489b93f231a463a889a9443243c7014a1d8aaa28721d0c6670b4501ce04f83a100e5029e05380b30ded287e36086cc943b12741638085046d21ae1f88a3f07e50da6149886a849b127412640fb96d60da407d49d198ba31c44e84a1b915a34fa3ffc7ff10020b1250cca0112b6187a1b4c36905e222045ca48f394061bac17388f28c4f1ae431348c9825615123f7c40911921fba4f2c9f301ea279237cc5150df1285e1fe80970c9d28566a3825f1a91284e1af8c8719351fce6a387f31a910e761ce82c2941b02bc16343eb87d229cc1f549ed93da183a505c2f912ad2826214881f07de025c1634a0783e60a0a4fec3cf00ca0f5a4f8c9ff0b9a27c21afc9c306bd168e4e185a286d7270c1b5468993861a22190c9c306410dee4e1837a8d6b270c35a43b593860ed24f8c9ff1356151a4f7c39b07d20fb4226808c93db2a9c30549eb933a205a4f4c9ff058e10a416a83d493cf19c42ac48b58aca182a405c51501320fb23f7c8b5058d1d0640584cd13f51cf621f89fe80931cf43a0860480530124014450187ae0f4c16a87ee89ff13fc280899893cb27cc01980ce93c7267c14c825d059116664e18c610d0631d419087cb0b312786120823f0639277e028831c93bb0fcc03083e893b7143c28b861493b317bc3c9878c93af24044b848479aee364434e84370d4e19ac249884709a619b42d08e111c06243c4bb8da30da616f62de8d828f97322c2db85c50f9527562b289a7045d274e30687e5058d21966a388651a9127462778c8691f71f9430688fa939b029c24f4257940604f4486425184ae094450749c78762183a0b9c9f7054a05cc22849c58142113c1f449c399520a546534307860e306461049c19abe0ec46ae47c18f82280a3d8c5f30e95192e36e87b0835327ec01f81a90692133426389488c8b15944d283d28427191432582c883b3076410982c489e715942798614937b021c149822f14ae08b2013c027034126be28289ad91fa2802069c0c101a60f524d4c11301c60f521bbc9f306ee0b0a2d6c9f3087e00e42d6499f940218c455786208bef17d42fb82c4933307440e68a0e932f25445508946932b301432e8c35186e074c60b85b893271eb42f786048e07273c3d685ef0e0526464e783010f5a263e2f7878c931b367c6d085bd1b061b023c0c2fb0e961e024c5c9f50f4e18ec3014985810e08ba2bac1790ae917264f985c90c6e155a321c9f511d2190a0efc235146e08da0ebc1d703be10a22bac2b10ae924de63e826d18fd22a64ff83d5146e0f5a3c0c03f13f51d364d286a08d0f25743c046838d0e1a0c63e8c7f18ea31a452e8c668d4728044d38544857f0afc3a646a1940a181c554860a87a327fc0468a0f0a0e0f421ddc3bb0d450df61dd86a086bf0d7c1be435786ae30e2183c30718751a8e45486a289bf22a46fa438989be366c6d84387870e110c1c48d2e920f0e1c69548ad870e34a226fc4df11590ee66da83b8816302c4501469f82f624da2c9c17d1212152c2c9869f0c651c3e0bd870e917b1594483489d8a7622f228cc9bb13f2146444e491988960c0c21347c98ffe1f22473c5ef0f4a18ec1b647518a2e1d4236cc87b0db11cd60ac873487930f244fd47f390ba097c43288b48ecb382c706856f1231125e47387f282031d944fd40c39406030c08084968fc30b5c4f687e08cbb19dc32e49838736112c17383f093030e6c40d497f8fb6256c30e497d93761822237c46d08de0b0a4bdc7110c0d18ae2c2862a92f3269450249779b660ee230bc617140925d647e89a50c15185e43a89ab0e16185a4b9c875140925c63378626896b170c25a47fd935e186a2ecc7fd140103b63ed85d881d727d40758a2b01d910de21b86a092db3474692437586ea0e0c27b81d3182d25a602d805f046525866cf8957915a36bc26f492f925e38320f0cc2b03c2) (ReplayFast.packedGroup 6 0x13dc33089f313f21994596835e965f26640d04a07854a281a1dcc59907712cb63f885909657241c69f4b2980660672593cba90a462e9a592c0a307e12c8e38287790e592c862e18546963f1df45474b1d93e6235c2c089028daf23fc36b4b1b85e216e258ccd3f162f35545384b15807210d40634b138a06021c11947739752043c5d3471792021c5c33486810c4d134e38289d886cb2b0453988650d661dcc1d0431b9be2380470985a106ca0dcc18a84d30636383c6f586ce95bb346c4374a87958e2a1a32fcc5318b6197c56e4b018fce1f22562cd911b4521be2d38ac10b691ade6298655074229842d143919bd629cc5638d8f1b4625dc4878e0310de1ac44ab866b1b3e0dcc6c583151af2162435b85a11a922194708839913190e2e1288391071504564fd842b084e04541a6472f8e5e1cb2536c41d0699290663e8c7f04e62902479ce0b11f63832406cd77158914064ff843f0a011fee009800f11e5178e2f189f48e0705ec0b3880c8e031e5438146898ff617b438043878d120e1a190c321070d1a2e344868a89270c84345437389260dca34aca6d0d292b1e5368d7c94e329b46bd435786ae29c2183c30714e10dae650836a94df30dc5374a358a2e280a1dbc00b076d21ce58089f289db13b44fa41a9834a06a20fac1f5158d039607289f48daf21cc36b425784ae280a4c9ca3514091ff64c989f48aeb059c2ba43f587fa14541cd844b01320b9c1fa469f82f21a7a2c9c17b0b2506f60de89fe8e1f05e4387479f8f3e1ff2336c5c10cd91d7e3af89fe8c6318c4500445d88ba280a3e4c8770f91239e47389f486ab04ac1aa449d893a29722ccc59905f127464e88a5c83b306dc0ec494b86021ffc4a543b5861e0ed2588c1590dc1023e0478076915f05740ac82c28b4722bc2d14ac59b46362c56243b582ba0ed205dc085017528a621b8da314511ff646d87fc95db090c02f824a8caf321c332449d95da27421c5c38b09390d7e32b835e9207240c4f94b0f9402256c3ed8544940f0a1c5034b0d89ee197a585c27b04fe090a17ac2f507710c2e1858a6e932b26545374a739aa629ca533c6bb14ce0c02579ca05061a2bca576caed190d2c260a68145141d2b4e5028ad30d412c1e4fb8c1903a60dea4e4c39b085e109a4afc9c912be1e7c4534b05912e201a581c2df0c912c062ac85710aad2bfe16f82c695fb23f422f4afb8c920fcc410845b09152be647e879085c32ea45d382e10f652bde2228a0e95eb1ae418087ff0f852bce50289cf12f52bc629d85350c0e26ac5024aef89ca1afa576c5c518d12bae0d0812b0a892ba65be89f3180a27d45c9888106e92b9e2278426950b07345424ae589be380a430cd4710c235222d2cd471a9221942d24ab3980a249e4fb8c1903a62aca46eca73124e2372571cd3b15812b860518ad895bf099c15e4add94ba13bc6434adb939e1f0447e87910ff12a962278aa4881b365c6cc8405081a283a56cc39b011a193a56bc39b011a0fca56aca091ad92b4e4848479108e0c32566c9fb13e600e421a8acd14f52b3e64f836a959714ec56546fb83d21bec4e14acb94022b3c29a8acb0f821b7c3c3894695a3382c4e98e0c959f28045658535140a1b7c39187210a952b36377889689db156c2ac84ec94f727ec01c8a7a8abf0c042af894e957b30d4537494792962af44a34acb9596056c4fb49ad8e8226b44a74acb850e2b2c0f98283054a27da565c9f90a6a1d3450046f1912e1bc23a6ca0511fa1d32564c8f712c1199e33385a2958f049c09d4ac592ee367c487895710dd2b0e04c824e958335445394ab780720d1a170c2e104250e2e1c58250956716e427b4ab1807600e430e4aad9aee362a0f4cd971b32270c206840503d12a9604e83e8929b25345528950948b295c1224231846229141194aab89ee3172551c56309391fbe27b86608fa30e6c21485688683365c6cc840f0fdd0cfe1a0833f0335178e2e987d089a7178c2694aa18d661fcc35b48cd9a4e34ea3f7c8cd0fdd2a7e6c58a9d9aa229cc6bb4a998fb62862216c28303fe10b254bc28702b6248a54ac4cb141d199e63389f916fa27cc4fa8b931516220445786670b8a314a52ecc5d18ce1df46388a5c952738046bb8def1523362c4b0456987e60fbc16d8568933726944cd4a8f99360d7a03bc0770c5122fe1f989dd117d2a2e5be89f313ea2e4c4408662950f363c34e86d3086e28a64bb850b8d4e243c7018e110b42217a1a6c34d13f5051e285814707e50d361a68a290695196632c85a281cb02740724a5f8b0a177a4c6ce0b14be38322cccd791b1626342cc8d9e950b0a440cd4a83812e03aa540c5f7058a165417d4635820618d253fca010fb6256c4d8854494fb1acc35b4a7b93f610d41a2497b940a26ac4bd480d88f2203253cc9f511d2176c3024a778e8615021f3cd4707ce3522381c71b0e0515ae3ed856a94eb116c227855a8daf1f5436b475f8b9a1d7a511c8d70fb6187215fc8e5057d270e20782c71383365c2048d98901f235c20c82f28ab7203c2ad41838306156a47bcd971b32103c47b8526908f170c406451b8a36144430547d1830e06142ac8603151a203a136cc7d04da31fa384c8d70fa1194605186508d6b1ad435b47018b2a1d2a336c7091019169642e82c881131b340448599814a35b22c4c66d09a5)))) (q (q (ReplayFast.packedGroup 6 0x100c327458d917e126224ec0fb0cee308455e8c5d0b1a12741af446d94060b94236825696470b9437c4b1d9c22212e2d0884a963325744a44b119c1638343ef84af11ed2bf64fa88170ff92b560e7803315d5184e40b86128c57215c3154a8393ea03cc54145a398d2168a566c44d088a26623b0c7610221217e68d8b3c90970b8c42f443b8876212a543c71b0c1d29860e780470a3d16b62968533141d13de4f98087052616b21afc0fb0cee308455e85b909ee197c629865506be2984332469f8ffe1a7c16246dd940a269436e456193f204f42b046dd8dba181a3a9c4910c0d123e3a9848e93af0dac4eb4a7b89c61a5a520c99903891dde14d877681db27ec46b80ed13f528a62ed89f893af22b40e0498f8bca2a6c250497d91ae161c24d47958f2a263a4bac2b313f12536502871b12f914de071853692972804497c95d11fa1512432c10502160b1a3fdc4ab094a283a34ec12b15f914de06084f083ab075450741c19a4a07046a08a710d1a363c34a869d14510dc64ba8a04815b02b41164177858e0dc4023836e82df05dc0b7426f84de09ac163451183a62af225dc92f1c150f2e02888c4873327e4288813d04850e46501850f0ff505be0b782c284330aac10c41db83aa076c16342e38a6e273c502428f936219bc4b885cd0f2604fc1e5824a84d3080444c426793f627cc5668039162105561478285129904564fb8ad513f227dc3e08391073212ec29a8a05139e0a1443c894b1a3a0ec455c871b18ce3014458830713ae314c62f8c75062205540e98a0114061354268880514f623f42af865d0c2a25544ac8abd1372316c3e58c7110ca22b4559866113a204543328c7d18fe09cc48f826905c614b450741159a4a07044fc89f70f820e4425d8399050a14d450289cf10f2252c68e8c67180a22c418389d718a6317c63a81d3076221d45208a011406135453d865d157a1f2c62d8c7100161a0c345868f0d2a2ae438d88fd13b620142a5866913f626b470c8dfd1bd634c46c18e431b560c440aa8d251a76056c13d82750a5a045437e8551071e2b045438e0b0eca2b4424281cd04ce193415e4a41940a21e4142830090cb0dac643852d022a2902347cd310d261a3c6a38d4910ca34fc42e88ad12362ad6643836a94f70c4417880fb17262df4227855d084d275e29a8a7a8e5f26c4337872f13ad29ee3e0839113f21c1425d831107320a144fb8a05157221e44e7894b0a720c044d68a7b13e620142a58793061a185450085b30cde1ccc19c494b940a1f0458c8301156a252c4a74b1989aa280a378c6f1058512ee29a84ba95d3040442b898c95ab137450144bb8f820e4450289cf09760e6443c88770602251c50043998a6a0e624a5c9cf1212242c4a54681915a2c62132c26502ad19a634086690c9529b60c08671164523664ad87f91299203643c89908a1727cc2f98b1c873b24f416343998f820e4450289cf13f21d3450043918a6a27dc50184d5073a28144068e43140a0a1c4fb8a0309aa386426e8d3109b613441ce815b1926074c63389f9180a22c4183800b1b5614ec29689ad1402154437e8af911fa26943a689471a3a2d1c1d8887510f221dc18888050a962df46c1811508f203ec4e18a4113b637f432e8685157a124c6308c750f962b3c4568d3f0d1a23644fb84dd1a6234740e98c0516fa03ec32e8abd13f2319c458830718c231d43e58acf115a34fc26a8a05140223f43a688771bfa21d44d2847913b6270c6c183b11b56390c70c85b318322acc34089d1071e2a3c6aa83910d2a120c285839891b3314c62d8c71190e2a3c692839103820e8434a86610732142c574480d93f61fe4258895b1401142e2278ad4876f355434a439d8a6a27dc5028a0309aa28042858a05140223f44fb8a0309aa386426e8d3103a630144588b4510f230646108abd13f2319c1838c6118ea1f2c005868319262b3c1c388751b060ec455c8e431b5614ec57c8d1d115a34fc346839d0e822544188854b040237f42a28889112236646b684e307322a3c4e88ab305e203ec5c98b7d089e10d4213439d93ee074c60288b11832308455e8c9318ce2d1c5be80fb1566274454789f7168e056c37e82870aa2270c64981d3180a22c46108abd13f2319c1838c6118ea1f2c5678d1d115a002c341838709ba34c469f868d140a280447e8deb09aa38646c18e431b5637f41c88483055a113c1da8455085a1efc0fc851705ca0e7445f864913ba35b470582c7076e03fc6a3450b93f614ec57c43999bd61a5c21b8a011a4a070469d880d14e22b046c78d471a9221946d1839912ee2634285448396fa27cc4fa8b931516220435b43919b5637ac6c18d1d1a4a070434a8697086e34ec50086b311b20e447058ad1090a120c4ee842314d92d1e143815b156e29ec0d687eb05052be63fc8af88d6f0e842e286b68b371d042a240898b36022246ccd27038234ec34a88d9150d2d164fc8a010a761d32224c479042211225a0c6b70cc62d0246ccac111b229ca5a1c5b51a392d062e283a0967f224446448258fb6209259ecd310b6a29f259dc17f0a4d2ce64fd88d70b02126a59bc43512312cd62a58279108920366f58a711b1e1a6c21b880c873b01fc1ce8a0885ff0b7c17f4b339236000c13643738ba6136218ac37306292cc62eb85e6965b319c5be80fb0b72) (q (ReplayFast.packedGroup 6 0x1c6c40647078e0e1cba378c3370de1127638d899085db0c041764383870612721cac3830729223e0c68a6c9043059c4474761904227fa2d9c5b314010b0616087608c5729844fb426784ce27da18bc3171699134e31589fa898f2c544f944738f5a134a105c4c7135904ee239820b0275263e50286151576181a3c2c98f13e90c6618c878492bf268c4af4305860a365a57bcaf715ad2b76011801f03cd09364fc81f704991b8601c86e0954727dc0ad8862951b0aac3d68242951327fc16a83f911512a1e06486e6888f1f045018515088d2a0601d80c694cb15944d38a4b11dd29764fb8043038e0154078424f9546093a520c42910d528ee47e8a3a92cb2b744fd461b92ca268430d4903920627fa506ca87140927ae4d089ea8ea71d4c50247a1838a012c506461b8f42186a4efc5391c31275e4ff8087079e273650088fd0b19018603580610489094e12981cb02ad261616b88c8860b36642078304929b1c444d3861481ff03fc45440cf93e600e4067490385a20f3a3a5c0470849165e4fb82ad0b2d13f616b84fc899f17cc3a58581099d23c61e983d50aca280416b86690a89231e5448618804f1b9c16380270849223e40083010f61184e4f988a70c25171e2e385e880970714025831c837f293c0df4821810a1d761fe83d28d4704fc18e45c98b9228122a7c1ff0e361c442a789f88cd3256c01c89fa8c4f23f4528424d849a27e22e4c94d157e22522d9c673134e18822c8c085046116362b285030c2915de0f982870aa9155e4e684948a2307f428188c2887b11440e2804b01610e5624e8a8e871b36844ab438b84a609541c5838d072a0b1a20ec9f702be135440f859707d1102659482c688070a4c4c243e993ee1b9c163813311e1033e4f988cb019d0f2633986a2819f0f6c06743498dda1402133c1cb0262071203ec07d0199027604e8628821f280c0e581cf0dce0b7c2c640f7821e03dc462423593e6020c21e81050189016e032805b07dd0706034805d07dd05ae4fb815b1481054633b89f718323084288407798b6226c63b87ca807b007c00c809708520fba004ca0310ea273c38d8a0111fa2ae44ed8009172a0bc433b8307001627d42278deb0a72386443b8879060236ac6c183b10afa16ac4ad8741180a27ec68e81d30cba0ed455e8c610d0600f409981cb11e100f601e801d0042001416f89c1103e2b4437c8aa50c9222fc6b68c6701ba03fc2788c75027e04e43e586f1112e1a2c27d83c906920d346fe8e4313e62df401f843b00ee05ac33485b30b22314c1ba8a5d06d622b40e08b2d183101de4f982f10cee0c1c0058c050cba2af463086830d1638642f88c191566240c52e8c53165a275a01ec03d10ea27d422783b1012e193c034875c807b1bf41634009940223f429c887710f20c044e783b10e36280c01e813f026604e400482df05ca15f42d5895512b625643a089fb04ce214413a827f02a226d44dc845b089e107421183e5168a17bc40b88c500a2201c03b82c282a3256c4fd87410e3621dc43c830111fa0ec443a885104ea14cc29689b5137205444ac895503a22d3c0e68a8d167905460cf819b025600fc31382ec80132804501803d0266273c38d88fd1572276c29c84031402280c01e8139027a04fc4e7871b11fa2ae44ed887710f20c043d68539000a15f42d5895512b625643a089fb02a2116c227841d0846002406d803910a227cc4da85ef102e156c46285950cd222620a8c9fb000a1eb4500887710f20c041d888750e360fcc1f480dd01fe028c26c85af02a20c4420f889706862a9401c803f13e62a042f7823514c905464dc89b501fe100406e8407081227ec38d887710f20ec455c842707920d2421d815113e600fc4c885ef0f1e205c29985c90aae121c4cc888f152e2394317863104ba15da201c8fd10ee21e418089cf076221d42be85ab12aa256c4ac874113f6100c38d887710f20c043d688fd0762116c227841d084600244288275136a2d1457e89910bde1e3c40b85d310422314243859511a2231c31788990cd215da201c9dd04cd0bb62a58a8084cf0b1c373803704ea066a11ac16b0cd100f650088fd139e2ae438d89db16a614b429989cf140214e447e871b10f221dc180857d12b627ec5a381cf03a2072c5a488751572276c3d683b1007a111421588bf084e0b7c172830f0dce100c1f7809300ba017c02d82c3019a134c13a827f024e08da01ecb4703a22d241b187fb13321b9c20182ed0286052450088fd139e21dc43c83010a7215f43d6827504fe08d413d8275140223f438d885110f2273c43b83010a7216ac2be874112b627ec5a3895912aa21d455c89db0f5a0ec40c4863105ae1f6401e89b905ba1eb4180871b02d619a4164858f066a099c2f78a7504e20fba01ec54b150217dc4ef878d16aa09c402d85ff00792d56327841d08460d1211ac23511ea134c4f94b5396a62d1c4e7853911fa21d41d8871b10ee21e4180857d12b225545a487ad03a2214413a85330a5a09ec4da89b9169e100c40b89910bde1e3c2438a8d11ca193c227836d00a20c725a9c4f105be1b9c5a34a8d8bde205c3d682710146025c5468afc96a3112c17389dc969f27cc4ad88f513f6062421a80c895332a645004b4d86220c0c5a5ca3913f52d260e68b4784f607125a2c9f313f600e406486da967b) (ReplayFast.packedGroup 6 0x9fc3828c0511620c1c29a8a05134e23f44df858b0c0e28d450183b1124e30144588307089e27dc1858c611626028409e8a5d049d249e5c982f1132a2dec493457583ca3014458830711de0c2a0f2c1e506ae30620f2c00b0aea2e040f28493192614e429a8a0516f228025c0c9b10926324c5c08b828aeb317c3418493170e324a0b8c8050ae900be017817100530c3c0144b878a6a14e45028b7914012e161788676970714d45024b818a722de45004b7b98c231742db4b79939e23f42d541e598a623bc0f28b7916f61c144e7815105e203ec5ca8b7f0f5a1e525bdc53514092de60f9828913ee0a940ad82828aeb16542ba4b7793f231a42778930962727e463385c5126126c663489f9001613bc34248ef8016318434147cb98c231d43e542a783ca0a9c21c41e986ae314c0058c5f0d05079663389f900161a1434185c518a6317a0f1c1e903c6079420640e793ea025c0e080e690bf030c29b83428e7b0c3c39e46558516131a2d1c6550b451e6e42f89fa8e7b10c4184803906ed1ade5258a650e7a0b0a2d1c6b70b450f6e201829302520b1c1ed8b12874f021c477420586221fe453089fa812327fc1cd8a8880f301e404883a7040a18a2003c79b000d06fe4fb84dd027a2ddc159804f037d15ae4d8856a844b089412e84d89167112c459407d80fa27ca539c1d313ed237646e8ac0817709541fe80ba81d727d404b81c101d51ace5608a73144e1aca39ec73d12052dde4fb804f09ba16125baca0510fa1722423c71f108d2dce20a841113312dc622d842684af0ba412b4b6f937611e43074b09879e0f5408d8b0896db10a4163877107e51d9e188842684b31d9c12c89f889ab1f0426a8946968b06fc18e443d921e10f2381c8790e0525fe4bf89fa966303d4589c03301a1297e3df86529487056c22a45af91fa15f21f8c3f10c92028c51a85ae91c301dc56744f992b61f4c27c45e58c7a23942f247f1934a28023dbcc670cb11dae4cc833e8dd317041804107820e27e2348c58110e51a3645f849e8b73290c500452f8d1a1a445138d3e88170a4c1368033081514a607d85b88a3b04f45a542c18a5214bc507411190aa214c160851d022103ce4fd87f10ed61ba2078c0f3012e03c2374c41914be1fd22c2c9f7027a2382269c4d310ae16143db440b98fa102c10786e88183030406e83f295f7308455e45f793ea17dc59882c4916b021c1198b131169038e4ff8a03058e10a416f83d701c61262058c04b016207123b8c2df14050f165a2815902ba0f1222cca0f08b21fec501473b87e60fb439d864915f627d239dc45b0e7627e21c8ca0309ba0e423b7ca010ce209743b8876f0eea1882498cc75191524b6496893114212dae69885b515c5286602f806b07dd264e2cb83e889831304500439f87620e7c4c949a393462862520c39b1481189e4e7862696d30b5c11d49cb98a613bc32c418382fe060a453c7971396229a0c1c18103050d7e60c89f7180a0d7a5b3c71b0c292d962b28a4b079d2d8e50089a515312d864fa836d0bca028c5464885910a276a260c12b09822afc3114b5f87360eb41d889ff140a273c3a64b5d946a144c30a4b5b846e01ac02f83ec96b327fc1cd842f15112d5e028848a91f300dc0e7819a815702ac057819e873327e409e8399048628d430746318c6223e430f8741032d2d2e5a589f696ab273c5024b4b89ba0c7218fc31106120c7c5a54b53939e28e25a7c58114452d36011801f02521b9c54b4b498e8225742a84b47839e2a5a511ca2313f51bf63a0895d0df90d163a086690689238e4fa863d11c61812332c66309de1992125c2430496017c373406193ee28bc03086e68ec71d8c4fa4a3785aa0d32485c9bf14090d7e0e9835e8cbf197c4e8847318d11f4622587d089e728d427946f78f421bda3cac6a90f291a2635d86888b7f21f42df46d592160c3423b85be820f04c451b40c5820e020c062403f807e1b540cc4b1d93ee073c3a54aaf8b0225fa3aec9ff01061d721a3c2c70dce00cc1a347b7955e177a236c2930aa21edc1a343498692066a1b2cd3b15820d946a4443d9c061ab458e416f93ee280c09e84d508da02640b7843c967b145444f4b2d886a03424e9c9d314312ca64e98a98962b280c4fb82e5088d2bf61438196957727ec4d3867311fa2c3a4bec53b10ee21e429c82b112ba23f42be45e992fa27ea2e5c5cb0bd128be4fb81c5145e071a122c05d00ce09124dfc8fd137d29b60ad8ab68a431484001830494c3113c4e44a5385be0fe41f64a4582660b1a514c39f0c0d1b7650288770db926fe4d3898e935b27cc145843100660dda077c04301dd0f264b383c891e3159427a861489fb27fc4fd866900760b7404188f107aa19c427e485b940219cc4ae82988f171e2c3c3898e8f87216c3e149a38c4604ac4ea45e793ea0aac1528a290bcd266e4ff839b0ec12176522824287930f24500436595820d9442e8d4693230a243df82829213255c0528d9e918f021c11789d50a06182a05dc0990175162e50288fd0b1521fe4dd887e8daf200c36b487f90ea23f44cd482192120c342ca8820901b27ec463862c8e1b281444c897a826b27e4010801903e604d21abc35718560c1c4588c0514a630b235ec9f702c21af228bca030a2e26fa1d1c9ff074621fa147c70d051d133e26789fa8e5f))) (q (q (ReplayFast.packedGroup 6 0x1c1e2268a0e85d71fec175470380a21f045594173827a0a940b98adb0639189669d85428bbf014409f81c28b3b308451d4579939e242a164c7790591092e0e385c51569071e5558994826f27e416188af026e092c0e345738ff22d4a164c5790591150e560890688a3234c42985de883b20bc42187f6859f0c24167437996560de2147cd251689039e5558b0c81cb039450080e702b61eb44fc82ab00a2280c09e8451063a2b6c29a8a0481cf056c5018051055613a429a80e50f5a27e4500813d13f62a6c31280e704fe16745ac86e681cf0b8c4fc8a0511fa269c5ae865f0ae621dc180827f051e1c342ca40e594062804072895b13ea113c02882e30a6a242c155865f0762281447e89a70c2a28d4073870713fe207c20e86e70a8615f2072c05105c6280429a890b0cbe281447e89a70c2a27ec50189f5089e0aac1d88a3501ce039438389ff103e1b9c27481590e051c1e17187930b9a21dc43c83010eb627e4383854b050213540044b8988020fca07ecb41158203f4494475b93ea113c050875a968b22b45a247f79a9234c4340454382c213a2287c9f702b61bb4274449f9406143c375849e8a8328d42a18540896f00cc500895b13ee073c0cb81a1096e05842be46d98fee1b62259c47509661d042be4a638a6a0eaa3e6c9f918ce1c2c3e6492794c637ba1bccb1706f2249a221c4ef142510f66fe88ef0886363c05286991b4610dc4bb843c970f314c53948bb9af21b2a0dac0871175048650182c30dd604840da845c97071ae44a4406f839e011c0374b819626314c03b4b7b86fa1a9a2a3c43b085e151a056c0b30159025626e80948cab19544f946ff8dfe2812047c1fb011d1b663e986d88a7b27cc39c853c96df382c4998e0c8b33360c2cc4a15940a11dc2e44929942a24a244aca0510f622525b2c3b7144e1a522c8c2550b212d1658b8927144f289c69d47098b021c22590c9ff10f22c8229ec54d058503d64f984310a7903be4fa80f501dd2c963018763164918b641c88310c59295e350860703fe1782438c9f90142178452b8870958f280c1cd89ff14020ec41d68a0511fa269456381ff11392b1e1d883ad0bc214ec3504a6f86260dba07dc0fb14de306429444439ada27fc6fe844295672d144fb49a982560cbc0cb47718ee213c2069c9a901a613c2120c9f5018e03442f7863f0ae908fe11f8241038d2a3e1d081e70fdd29ce5868a13108e29c6277849494c7255c2908d9e812b27dc02782ad012929765c2866517262df41498a428cb727d45c988810cb528ee0e98abc85b7112c00e82db148127b62258303139127460e987ee929f056c50344d78f82135c4a747d1839e072c3e844078dce2c0c200c6e70802101c4cc49bf8a521fba486c90d13ed26c60eb890d838a109409980430851125663387ee816f02f405b890d05a202f44fd8adb092926564fc8c6909de31c455a413b824e04ea384c70913fd0bc61788a6f18322c6a4a6caab14e5226e33f889a91c3197433086831626238217bcb8505ed249e6ab8a70920f355c56346959aae1a52477cd55158d14be483852e915b241c6a048a1915a14ba1b5cc8906d5211e6448a8e86af0d5c62f467786ae3182005c35700150c1e1838c5e8cc30c1c630465d860e002a1bac3750cc103ee07d865c8ccb03ec33b42f185e21972013c02713ed0fc643583f0868f056c1a34383870619920b7c09f02dd1cbe43b872e8f972dbc50247c382fa1f0a2b5c56b13fd17962f289f4868b256c1a2403f825600fa3bec94d14091c164d28b6487930f2450046dd82f61b722f3c2ad0bcd197e3be8a048aeb298c4fa44f993da281221cc4f913f50a9e43c884681c30aac05180e10c0500f631f80d0805f14e40f28d1d005e00f438889cf140223f421c86b90d760a9a21cc95b11fa15f2153c86913fe054644c8af0807b30641ab802f16fe03ec0a88c6111de27dc6498321159e2c4c0ad8a06805f30641ab89f7005e1c2c38889b119260c84567857502a20bc45c9815b0e0900be60c835713ee00bc18588ef007a056c15389cf0cbe27dc0178435007a079468e815b054e273c21c8a008cbf27d45c9847305e215d455983870cbe0daa382c7110e1622844fc4439947223f41888704807b00bc4fb81e51a3a058415386b90d7610e429a803d14011df64e78a3a8e07225c530403d939e269c47e89bf129a181c3868a350762280c4ff844f103e2b6c01e8992887300bc4fb8161054e273c60c8357061623bc0f28d1d12be27d45c985ef05e22acc5bd8c5d070e0dac4e8877d0f0614d46348a0111fa25344da87471372298c3fc8249102d0a9e60c8357061631844778c9306422b3c5bd8b1315660bc44508b92805f30641ab89f7124e05a43548c930872249c0b486a9192630641ab89f7055a0a9c1908acf005e1c0c354816911411c0e4fc8c670f9605444c8800106121c0c158443997260bc40a888ef18c20c845678b13054a10e2493c1e51a3a1fe429d81e51a3a28e4500489b8d06226a470cacf0641226e47083208e0b298422789ff084e0ec4578470381f62dfc1788b950b821c0c53089fe8aeb318444d41e583ca30144588307124e079460288b1060e15d4345899503ca15d424987050d1526566298c5f00ee0c2a493c9b10d16226c60288b1060e3184185470599260a0450082e304f6) (ReplayFast.packedGroup 6 0xe1c4fc85c513fe02946b78dfd0b1e34c46c185b515b636ac5308693118214d454584e30cae0a7a101cd1d066601b450189cf0e2203943ca89d902ea01cc0aa81991bd63064185867703a630145be8529155616dc005868318ce31c4125838713f217144ff80a51ade37f42c78d3100a2360c3478a1b09c61a5c13d853509d2073c6d58a61131a10dc54586a70cae212c5c587a280f301b44e783330e2203944ec817500a2201c388806d01ca0ccc4e782a513b205d40288a03027a0c740aa89ff0a1e13a41cd8b590dce01e440582e5091a1caa0e3c86d026f195c09b4199866601b44e7871101ca27640ba8a0300a206644fd81c702e628020e3c33300da01cc0cc8311140206c64fc89fb02aa163c2f789cf0e2203944ec8793134e071c57c895b088220bc1a887f5101a223c3e986e88333273c03683330e2203944ec817502aa06641528a030a2a014427489ff0a1e27fc1cd8b590dce108c04c83ee8333066447e8a0083330a1c4e7833300da1c44072879513b205d40aa81b11a3a0cb4197833111f2232c0cc822b0af506c64e7871100da280c028833301ca1e544ec81750b1e01cc0aa89f91402269c4ed8deb18320c2c33b81d3180a2df42948aab0b6e002c3418c6718e2092c1c385c513fe0e6c0528d6f1bfa360c34784e30d2e09ec211853509d236ac0e781cb086e263450486a7151608d442541558f261c4407289cf13b21ae40d88a0311320532039c33300da273c38880e513b205d45018051029e0554028833300da280c4e7871101ca27640ba814f00e627fc1cd827b0a6614b4274850f0a0227242228507133105564fd87f903ea05cc50041379a62360c3478a1b09c63494571843c80e70ccc036814f0e2203944e789d902ea280c0288311047e0ccc036814f13fe0e6c38880e5139e27640ba8a0300a200e4184830f1402269c47e89db056a0a9410180730a1e108c0aa83f305be04da15ac9cf00a20ccc0368a030e2203944ec8175029e280447e89a7007227fc0aa89f8847f27ec0fa8173140107d64ff84311402071e4fc89fb13fe0e6c2c789cf0e2203944ec817512b62b6c57c882f101a0b5c3eb87d30ef20c042eb84d911521bb42ef415593b610c41cd828b04f6108c29a84e90a1e18540e781cb10320fbc50482df01461b9c0418240829f1c4403680e50666273c3c989d90d7206c45018899029b26ac38889cf04f614d413f8af315a619442b040e393fe00e41a4406d939e01b435485a5140101b64f989cf140223f407189f3051601b2071c57d0e82256c33489fb13e60a2c0cb8229098d03164f9843505a20dda036c9cf140223f45018373027a0b845018373027a27944ff839b014a35bc5bf89cf140223f438889a713b637ac4f9833300a200bc07184fb0cbe1df40a689f3007227fc218839b02c228043a381c70f8201b42fa89f3007227fc218839b0f5a0ad4268848d138a15d40a789f313fe10c401c80c501221b9a0a7c19b029e08fa036c3010002055447a806d0a79071e28f89e114a62a1a0a6c1c71a3a1fe43c882a50e05038e0288a01139e23f43888a03134e276c0b089e513fe0e6c4f9843106e600e40a687c10a6a197c07189e513fe0144501837302c20b340fa86f281c70c040aa874111ea232c47c822b01c50b864fd87f90f220a94381429f96562e2c34b8d8f086e368c353884a838f36ac501813d0cca301407d866103a630642948aab0b6e276c6fe8d8318d2071c45084e30d2e10dc14f84dd091a11ec69889c51c16286c5c986a71096368c6c7828f162e0e0c0c3818d05c10a7e0b082a5063908fe274823f053e27ba15ac51f0b0a27842ba8a5316b908d66d1865715350536501813d13fe27cc28f88b9063a117406b81cf01c60ad40a186e7029a08d44cc437393e627944ff8431073602946b78b7f0cca301407d866103a630642948aab0b6e05844e78a0111fa1c446f5865d0d0637f41998d8313f2319c3d68c7104960e1c1b989e510d227fa1b9c9fb1a361fe43c88adb1142138c34b858f083a0dcc4608d8f09f6368c5bd884a86e705840288a0314022b6c45c895b066627e43d689ff014a35bc35d86b9139e23f438889a713b637ac6fe8d830b1e10744608d8f1b460df4353884b09ea038c0e784b70bbe04ac1b9881d13c628f2425ce191c86212c6d5891093cb1aec35c8a0111fa1c440a84333939e0ccc3548a010b4b257447e857c866727d42278a030b4a0ec40288711139e0ccc50b8a01134e23f44ed881f0dce0ab40ad84e8866727d42278a030b4a0ec40288711139e27fc55c8a0111fa276c156875b02b60ccc4fc800909d2045406086e6924b1f0449240cf91fa273c4f283e915b613844fd8741019d169629a865f1401096663f825918f906360118021125105fe0bf81810b49061e0c3818d0b492e3600c801b125125c6388887710f22264180897097172c5c5a1828e96bb03143734579940a1c442bc44f79a4a13dc68d48c1918227e24b2cd1b12ca169c48345998b32255a50fc9ff1ade029450f4b5381b61b9a460c98d10da073c2ef83728b5f273c2d746419c16383425d886d126619021b9c75906e5038e3ae80e2818b03144f946f393e61cf437988c1058520a6414882f128d2a6e1478d8e908720ec421895094772dcc1634827814615d20d8c1b303621e323fbc8270e31)) (q (ReplayFast.packedGroup 6 0xce4143866f007d03be29a865e81b327cc50089ff01b221e443b83010b5e19a41458741032e15cc4fd8229098d00fe01f82ec81d71e4c4e782a507621c4447e8a630a2a04f44fa875b0142113c1da80430ac62c8c07485f312e21d1412640e981421e3439f8b0a819f27fc2e689cf0e2226ac50088fd14c601e45018515027a01b435c86bb02c22264386875f075a04ec4fd80cf0142113c1da8751167a0b340aa40cf93ea0a9406782a50e22280c33684b50146081c2b040cf860205542a580010faa0ba412489f10a8e236c46880eb013e026444b82c3006203a43a084e1019e187a075c75108b6239c24382070ac103a65a9819c81b3280429a865e819f012c52340ab8aba1d9a03ec44b08c101e603c88fd140101e6055839b00da27e403c807d0896280c17384dd0e22273c4f689fb12be033c3d685ef01b2204450089a712b6276c3de80a31316180c31c863d0e321fdc11284f10ab204fc495846881b30b9c26e804f055a051a067c15b0736112c50189f5055a280406c40ab815627fc4d589f900f201f42258a0305ce137438889cf03ea298c4ed881913ba056c06789ff0f261c444e787ad13b21cbc35d814c819f27d402782ad019e0b9c26e81330272112c4fa80e9009e2a944908a6e819f072427881130dcd01f603c8a0305ce01b438889cf019e112c075839b1402269c47e89db07d60fcc5a880a307f21bb403e40eb93fe06c450040cf80f2280c17384dd13f21c440278457055a2b1c06787ad028e27fc0d88a00819f27cc03c804f08ae0ab40788ac702b6280c4fc80ef019e26ac563831914061c444e78a0111fa03ec4ed80ea819f27fc50080cf029e27ea0a3cab30a1e04de09f83f080fb27cc218844b09ba273c4f6846113f60d7418b8af902c221040e188b90f0a04e4163810d00fa0c4a07dc8fd139e25ec43b8879166e0c042b989fa81d7280c1738aa5009e112c26e83910dd6127c1898557028e22fc1b780ef07020e1415182c081bf0ea4514407980f22de4500407980f223f450040ab91fa280203cc9f901f6280c4e7807913fe02ac4fd87f90e9e037c29a8a010f5a17bc4fd87f912be1e4c03689cf0b16256c57c80eb136a26e440b836d0aea20b42eb880d0fa61272075c39b02b6113c15680d881bf01e44ff80ab13f6280c4fa839b089e056c1568a0101b3285c56d8597029d02ae143853501d6273c38880fb13f21eb44ec86bb0d7217bc03c8a0300da02ac50089a70cbe162c06c845b11ce17dc1b6828504c609e431e884d0baa187c11d829d14e903664fc80eb0f5a03ec03c89ff139e1c441cd85350bde10bc50089a7084e36ac50189db1bd63014458830b0cc22c4c2e28c670cba1a140e98c1901562e4c58d8aab18e22ad41c385e31c86056c6b7806d1c3209ec06c83fd00b6193c1ea80a304e20cac191832d048218e46a38d1d1516071a06ccdab014a37f45018d311b061fcc479869309c61a5c21b86a71096368c6c78b17143634740a7832f11f102ae4ff89cf0e220e6c0ad82ad089e081450b8a01134e276c40f85330a5a264c37384d109c213a43a0804301be03645048ad901560af2075c0791ade27fc4fc85c518ce3014458865d0d0a074c07d8a030e22273c70c89f5172a0bc43308b1302b60ab41cd842f089e285c1028c1916362aac6388ab5070e14d47218a01134e09242c589db136a26e46d58427103e09d44c986e715b613842748deb1a3a1d044ac8043033629b45938ad1064e2df46a38663026d01e607d879313f201e4397871115e101e6101807913f6142c4fd89ab139e2804587866f0a6a1c3203cc9f5089e27e44e78711135607d450189db01d609d4500815b089e273c4fc89ab03ea1c444ed853512f601e4004811505ae0cec06086e702e5080e07d89f5089e273c4fc89ab03ea280c2e68a8302b60ab4077820302b627d42278a03086a14d403c8a00840727ec3fc88d714022c3c3ed897f029e19bc590870881f703ec5bc8a0081f703ec47e8a0081f727cc1458b7f0cca301407d86611626074c10189ff014a35bc4fc85c518ce19743428dfd1a62360c11a89fb1a361fe42da868b0d26306427185290d2e2aac6388ab514362c5c6c78da3140237ac1be839b086236ac4bb890f1c061ac404380f50fba14d44258ad107fa13f211ac86913fd08ae4f98039087e280c36d83110e7a0d0c26a81390185080e0d88a0083eb0eb41d886a083631c4447e81f5139e23f44f9828b02b6131c0d8857d045223d20fac9fb0ae61ae435d8150836323f438886b90d7605420b9ca4d15d5055635c8a66829f1c444e789a711fa2b6c4ed853f16d903966938d3b11b9033e4f98435089e280c38889cf16f2269c47e8b5f13b6056c145853500f227fc3b3881f019d01e647e89cf12f621dc43c876700120c0426a407396861ad2036c711139e0144199806d01ca2764501817500e605cc03c814f02a905ce152851c82ab0ccc0368073107606c4500414f80f201b419980731076053c0fa407980da0ccc039815513da27fa039c33300da273c38880e513b205d4501805100f227ec0398173140101ce199806d00e601e44fd87f9036228020ccc39b089e282203cc19900f22804101833300da273c38880e50f2a27640ba807302aa06646f58c19061619dc0e98c0516fa14a455585b700161a0c6338c710496) (ReplayFast.packedGroup 6 0x1b0420b8a8f0f350b3e21b82ce862f029417cc699158a0ad61be82b48547091415142f7853a0c52170c1d315f50b6e6c5817f153905760e9815c853f288414f42cf8f460ad2160cd310d262d0c45041d59b2e3664182841b0826075215cc25f1b1610dc12d82b58d4e25dc1228a2105470c5414fce11053b168411c42919b3e0e22142c6cf1c1d09e626f86ac84e3137c7024267921e1ab212fcd8f0d35096e6c78da4849f1974342400b80161a12126c67f0d09092e32e8682848f002c34142459c8619aa11fce430ce908e67218588819f033c50142358aca269435b422b946a291a04cc09913f108a60068b0482df28fc0b7420d88a227ea105c4d313f506d60da89fe840f008c16d4095812a27da101c17b0f8507de1d282ce839321744fc41c782f21b720d8c379006d05660ac8a0082bb0bdc55e4159806214d42bc415789c61a620aac0450385053e0518b56819327ec68d80c8829b0aac30240f181e2128c3d941478f5e125a09dc9fb085e28da09cc805128d04be39b87fc806314e40184123807e27fa090c5970331044e2c183e0820f1d9408188f281f707341488aea81e31ecc254877281df255c07282f881d312ec5b783350c81036668d89fb1a6216d434040cf858e0b7c34640c99a4a2daa062c97510e102c66c180b08177073c05d40998132286412340bb880215a205bc8ff0a4902c636980a11b1d029e6c1869b0d2e363c0528d6d051d02864778a27120d01e6560897711de1e8a018c0310a6a2812036c43515cd01867058e0d09761f7c479886d126a24cc40b83fd0b1e29d4138864e80b3010c27440379a622cac5c54031806201e438889cf14060bf426e82e7027a1454500847509e2269c01b80df02b60a945a58b1d04ce0d8445f4037806201e45008b79140604f426e851505ce13c438889cf13fe00dc01880791402280c09e84dd0a2a0b9c27882fd0e22273c2258319007e11f404f86eb01f500de4f980cf006e00fc4fa881b02b611cc08982a500c100fe1d683b10dbd00de28a82e7158e233a018c03113f6028401f80791406145409e806d006e17bc0ad82a5073628044d388fd12b62b6c0e2804b0a7e1bb40cc80590132193c22d8147017501665008a0316da1b9c22d800505be294c27880a3095a1e144f38620806f00c44fd87f9139e00dc51c8a00806f27cc01f8431073600c44fd87f9140601e4036805905ba02641fe880b0106193c174845b109a211401b8419127e28043dd89a716d20f5202cc1610d761ae44f9803f08620e6c01889fb00f2280c28a813d139e280447e8adb00b20a9403c4059838a012c37386ed029e14dc2268445010e04ea018c03116f22802018c0a1007e01e450189cf006201640588473054a04d202cc0791406145403680a7016e073c0e586e70332016205bc079014e273c152815b08e6280c28a813d00da218c3e084db09a2082c50080e909aa016418889c904ea09fc296844511f2096a058c42f13e600e414580c8814f280c28a89f30516029c52786e714020b544e785730b5e1d0411540a793e60a2c05385af1401029e4f98039077e10bc3a0819b02ba05640628897068a280202cc515003a008c16f83f90246116c5204031814203642f78079054a00fc1cd8a030a2a04f403680310032007c04c83fd0332193c22d8147017500de4a18945108900c603c89cf054a058435c803f085e0e6c501806d00621d0426484cb140203bc47e84e1062208142a5842708b614d409c403182c21aec35c803f00f2273c50089a711fa02c401886e7020e2d62018ca0100b200dc01880d91406273c0368079007e028435c86bb02c2269c47e80b10f820a94217839b0a2a04f427480a7006e00fc5a68428814f03c422d844f02460b1c090845b11fa269c38880a100f2273c15286bb0d7200fc5018515027a01b405b80a70c0e04e459a830082430484227839b1406029c1728471059d048638688a8820f226456540a788b6280c28a813d041a029c17483e5108a2a342b088030bed029e10685ef1406145409e873b07da1eb404f8107014e0482091ca0111fa269c2f78793085e0e6c388800505be294c39d80a30f6a17943c285590ce21dbc19c8a8881e321ac32782e505be1234242809f058e0b0c091812f0472055a02cca011406273c0368079007e1ae435d8161134e23f40588adb0f8210bc07881cf03961b9c02c82df05aa0c44520834308b6097c42440f182c20672058c2a50736280c28a813d0162071407886e70062294c5ac809f0dd61c320a3c63f118a091209dc3d907aa13fc38641398cbe1e0c41940ef9406145409e81c5009614fc0e686e705be13c40778a4081e32804217839b1406071402586ed0dce0b7c16a885f09e2274c3ed88a881df129c2268af681d711141b184f081b321a401f40a180f227d405082b3007e280c09e89cf0736113c32786ed140203ac4fa8a01007e0e6c50180790142113c32786ed139e03bc1da803f0736280c03c80a1089e193c3768b230a2a0acc09e816109d2010c06c40ef81d22a8a075c9fb0ff228e456d8161038903a610284d481b307dc127403f807e2de4500403f93fe01e45018515027a01b438889cf140223f453180d90f26033c2b985af13f61d044aa895901de21dc43c82a501d617bc0ad89d908e603a43d287b510ba028c2f28a110572))))) (q (q (q (ReplayFast.packedGroup 6 0x2264337872d08ce03d202cc1cf00b1033e0ad82ad0a7e0482065cd6f13fe01d460288b11bfa002c29a8a0513f21c2c0e98159192636ac2188a011bd623f429d890b0dfe360c1d880a50a722b9c70c8b9305e219844708b13159e0b042718697086e032c6b78159192601d460288b10a6a28144fc870b1402002c4ff853b121610c447e86ff07622b9c5c982f111c219845898acf0582138c2968461088a058c29c8e191bd636ac6fe8a030516056c0e98c1916362aac58f8037059e1d9414d81cd0506085c49140cb81b21e8c60c89771636288455586af163e091406483151aee08e46c5832a80eb14d44fc853b00ea0e4450040758a76002c29a8a0513f21c2c4ff84311402269c47e86ff0b1619cc4ae894b10b6098c29c807512ba19cc47e89a70e1614e42308a610afa116c36382b103d606e439688690e62060c3bc40758afa032c4fd4059855a0162005c53b062234c429a8a0513f21c2c0ac828b02b6074c6498dfd097e386400589ab0c2e28046f588fd0e9a25f46028dab11623064185867711c22c4c56782c102a20564649800b0a6a28144fc853b14021d344be8c05116212fc47e870b0616238460c867716262b3c16084230a6614b420f8dab0762185c50189ab13b6162c6f58d831c3237f469885c518ce0a2c0ad81d300720c24187836f1a3a286c3f58b4d1322290c14d89f517262c6c5558b1f1a4a34ec0678333014e10dc08780750516056c448808702e603440e881cf03822bfc56b40759ada00dc078830f0612351c49483250dc201d2078cac11aee0ae47058e0d0eca11fc25680f108fa277440c8663014623cc2028b7f0eb218dc2e5410f9a620e841b280b112ee28843578245062a08e42d08e111c26382c70687df0ade380423f84ab071e23dc6f78af714fa25846b688ba819f05644fc853514020a2c3f58a4313ea0c24187815b13220aac502874d12fa2d3401c83b10c2e280c4d5870b11fa276c1888735112e01d4377865300f6043c1b680a301a2248c0b984cd0c7e04ac3ec84e1066e15b406785fb044a086a0a8c9fb1a3629fc3ed8a3912b6286c1008ad502a22ce40d28b7f020214a442b8aab131a2c7c15a421b80060b22071cd6d01b1002e4fc85350a7628042c58a35140a0bfc23a870b0dfe0ec44858deb1ade27fc25f8e191bfa280c1888d310b8a319c0ac815b1926107c2968533084636ac0058dab08460564299852d13f214d429d8a010b1628d450282ff08ea1c2c37f83b11216269c6f589ff097e38646fe8a030516056c01c830f01c628044d3847506221c2c42d86731632176436382630d0e0b340f581bb037201c43968a4301ea1d5c39884ec81c70c2c0718d1d0646382c706856f08fe120423d84ab095a2bdc4ee86e705360712005c9fb1a3616d43c88a3918321f0400584930d26138c0658c05061622c43308b13159e03641678e0b1c1a15bc23f84810fca12ac57b88bf0536012a065ca0112b6056429a8a05134e27fc385828b10b619cc2ec86ab0d4a1b1c16b881d03d606ec0dc872d010e086c3ab8731148613b42ba80cb13e90bfe4ff8535140a27e4385853b1402242c0528d831ade0bfc4fd85b51a62346c0ac8c930b8a319c25f83111832002c249869309c61a5c47e87910f8228e42c58a350dfe37ac70c8dfd1406056c0e9841f084636ac21b83290f8228044ad8535140a0ec447e89a713fe1c2c33985d90b661aac35286c705ae0bdc40e808303722db4396800314a90ca6602830b116219845898acf01b20b3c3d18e0b1c1a25dc3f28a2102421abc5c9824516360c545558239163e1684064838285ff27fc21f8535140a00e44fc870b0a762804485858b146a23f437f83b11bd612fc70c8dfd14060564145815b0a5a14cc211830f061236ac17f8a0111fa269c18885d91632098c15882cd112e07e439a42ff85fe27fc21f815b065e0cb455b8083021d0bfe68e830b06461fac04389910e6a034414d80750675038e4ff843f00720a2c0ad832f06520cb41c48ab701c6065c04183c702561b9c4cf860d05fd0c8e60288b10a6a28140178d6f13fe34c40ac8c930cc22c4c56782c11436138c1678b171a8e0e4c1cb832506462a1404383d0859f360c05282ce875b269c47e895b13b6138445c8b6c874b0b5c56a4391940a25f43a64389865e0cb447c88cb13d2020e4ff808307fa0f521c2cb2b06650e0e5498e1287030ac42be421b93fe021c10d83cc86f31aac3528898853f1a645608437053d0cde4c887bf05860aac15688270ca501d63df82c3066e01d214fc6a71aee0914562829e86ef28144d58b370a7607d207bc05101ed0dce43e887b0ffe2162109c2d7140219cc4d3892e8197084c06542cf8d2e0b3a195c5a112c21f3c70942f7940604cc257845c853f0c544bb829e856b346c6c180c91a4a0cc45b280b104be0ad20f3c24505ed078611c831483bb30ac61681e103ce077419540fd98ce27e407e80e486df26a4587436d80720a2c0ad8ab711960d1c0d681a701ad0d8e1378458821b0434250436183ae1d2c21443519c3216821a4c7a70f7228421a2c4bb16de03a450887a70ae90cee568810b0ec90cd635184e6866323bc19880a086670edc5b283318b6a25b2195c411082a283a193cdfd140638447098e0b1c1a1f7c70084af124d0c766b789ff12c20e346cb8d99081e) (q (ReplayFast.packedGroup 6 0x281447e829f13e627ec50089f716fa199460c82e10a6a28144fc8dab19260dd429d85390b162be470c8a35140637f43e080cf1bd6360c4fd85b51a3627e42e28b7d0cca319c12784930cc22c4c56788a11a62286c1db89f3140a0dd40528697086e27d412c837b129a35bc58f80d901921e8c50589771bde2b9470080f11c26079a1bdca051402269c4fd8a7f0cde0d4a14fc539140214d450288fd0a7614b429980e883bb2c5c14f41d7929e27da074c9f7140a27e4500858b1406269c385898f146a1a841d889f306ea27ec4ad8e191b56324c4c08b5108960b9c26e81dd07fe075c1f580a301d20ab42be8169121903a668d89f90b8a2df43328c67049e124c4fb8c1905c219845898acf11422814500858b1bfa26e44fd89f312be37ac4fa8b9304b222045558b1f1a4a22b45b28393059e23cc074837a872719944fb8c1905c219845898acf1a3634944568c6713f20a3c4b28d6f16822aec602439194060b9c26e84f0871b0a945184389940229fc3378898857327dc09e851505710d4e4fd88d7140a1a84153835311310dd650089a713f627fc3af85cd11ae29fc43c866f0ffe1c244bf412196fa27cc6bb8d791ade1e6c09083a1180a0dd21c1c901170501660ad805885eb360c05282f486f71d642e3437793f631f463f85bb01e61db43bd436f9236219c48f436d8d7620044a4436b8d9624221b2c0a515890d8e052869884a704a41294047808e27da1a9c7ff155d05662f18158808f073c02381c2867327cc4fa888117262df462d815d13ed0cbe00c832e866f04846b7432f93f200843948a4914ed0cae4b58816865309644e8432583e60a1c5a38a1c864727e415281f30e85089e1138215050501ce59980728637273c34485ef16020544248857d1042170c36a430d93f6235c4e7887910ee0c042be830d13f61fe426784b0861f17bc3d685e285ff0a1c0ad81a081fb34740d880fc84ab14540f982a5027a0954561404d82b60c0c0268806857f29f42cc42b98fa228ba0a8c5ef0d760c042488150856b362c5c68a9c8547314c15142a9850e290a151cb0d04350a76183824a8517018c16340fd9a4a1e8c69d897715822ab407e427981420b3c36882b881fb1a644b0843701f909665be865b13e508966988acf14362e2c58b8a1304b20e3a10dcab514e20daa0f1c1110c8d06e617182f8830727d470684bb10da0afc0c14187826a24a20bfc0e51aed058e51a85130755056640789fa82a3170c2df40fd9bde03f2090c9fb0fb6259c2f4410f8f4625dc1dd86c10d9a362c4b0810d9be209c46fe80f1063503f613880fb84f20a8a039cd3100e60dea078cdfd0d5d032e4b0838d081e2a84360402f9ade27fc160802e80eb0c4c225842680170564005815b140d01be061813a805f00dc27182ce8017002c29a8a0513f200bc29d8a0111fa1d3443c837713f61f6c4ad85b911321ffc29c89fb147225440d281011061012670083151c260a72017c53b13fe002c50184dd0a6a28144fc870b02b600bc4fd87f9140223f448586ff0b16256c1d88a3505ce22cc2258b510f7a0fcc57c884308c2028c37680cf10820d741a98425075a0aac019810d00dd00be4f689fe8017280429d853513f2032c30b8a05135617146338075180a22c41278dfd1a621c2c0ac828b02b6074c64988fd0e9a071c43c8dab001627ec68d85b50ff21f6c4ad84930d262b5460c830b0cc22c4c5678a1b1bd616e41628b3916fe14a45558b1f0a7227ec5028e1914720ad40d28ae8801730640248d6d0a6a28140178159192601d460288b1001627e406586170a761d341d8806d17260bc43308b13159e0b042718435084e1114299852d0a723864145858b137226d46d588fd1b0637f45018d310e16074c58d8aab163e00dc12f80f10a6a185c29c8e19051600e46d58a03140a26ac47e8d831bfa056c3ed895b02e603ec0f187650f4625dc1dd86a7048a0c5411c85a11c2237ac51040f19a3a349469d8deb169a03f40ad829b039a03c414140fd8eca0ae46bb8ac101fa043c0bf818710c20e3c5bf87790eea19c43cc8338821f0bc458d8aab163e34c44fc870b158203f40bf818710c20e3c5bf87790ce21e7c19c856d0f3224b2078c217124501264fc85350196281429d858b137226d43a689ab0e16224c44688910a7203c429a89f90196002c502853b0e9a0ec42188ae713ea118422d88911126162c4dc89b510f21c2c0e388fd135601d41458039021e1fe4402854b0c6219bc2dc82a90e8225044ac83c50c96205c39980490bf61cb2087c9f90a6a032c0ac8a050a761d341d8800b0a5a185c2308445140614cc47e89ab00ea056c1458891007205cc0e6876513321bb40e781d119263014458843115ce2e4c17888e10cc22c4c56782c10a7238646d5870b13b637f469881d318322c6c5558b1f16560ccc0878159192601d460288b10a6a27e406586170016281429d874d076210c45738b9305e219845898acf1a62074c47e853910f21c2c0e38c1916362aac58f8b2b11c20b04199852d08c2111450185331356056c1458891007205cc0e6876513ea116c70c888d1b5637f42da895b147237ac3e285b9059e0b1447781a5036606dc5b58825118a13ac27b410f9a3a34946f586311a760b3c4838ac1031a141c1b140f193f60bcc3fc895b147215fc4bf8ab1034a) (ReplayFast.packedGroup 6 0x1860448061013200c44fb409980c214d40448579140101864fd85390a6a281450088fd0112273c4ad836d16fa1994629829d060e386468d89f313ee30641708c5b00ee1a2c04c8d310b6a23642d786e50ff209244b7869314061f0435c8c0503a614a41518b0d14360edc05d8377142a018409b8d6f162e058a030ca010a72022405d8535140a27ec4ad80990b5e1ae44e788fd06da28545af8d830b6a34c468d8b7d0cca314c14e830713ee306417080770d161a4c62d86e503a6301429482a314360edc6fe8a031b5627cc1298e1913ea2e4c1878159110217bc3d6835f13fe349406480a700c203ea0b1c9ff1b0627dc0e98dab014a1a5c3d1810d1416032432b87ef18ce1454067413793f6256c50289cf061a1d32086c977021902ee4fd80990b6a34c468d8b7d0cca314c14e830713ee306417080770d161a4c62d85390a6a281450088fd0112273c37281d3180a14a41518a1b076e2c345018dab13f231a427787ef0cae17840648d1b1a4a34c450d89fb0a7214d45028a0111fa02244e786e5180a314c70c8b7d13e627d45c988810cb21e6c05d8d83014e02c42cc83b9021b0eec09b40bb819235e419889fb1bfa256c50289cf1c32043418d8d6f03cd02664fd85391402256c29a8a0511fa02244e789f301321c6c05d89ff11ae26943ed81c716420c042be41379bd6012205dca01017614e4044809916be058c29a8a050e3627ec4ad88fd139e280c4fb815b055a013c22582e70afa2d2c2878783026d058e29a8a05011202644fb89fb0a7228044e7815b0372280c04489f30a6a14e45008099017627d4502870111022df45c9835f1a3634943328c53060e27dc60c82e100ee316c12c81d3054622b414e868b11422d940b18c6716be112c6d582e71bd6029404489f50f5a27cc2f78881172627ec29c8a0112b614d450288fd18a6273c70c8b7d0b6a23644218839049225bc18781591bfa09c41bb8d6f064e07720dcc9ff0e9a2b6c0044163940a27dc0ad89cf050e27ec0b18a05040e15545018adb07ea18ac163416393fe1d3456d8008817714d45028089013227ec29c8a0111fa273c44a8b75060215ca04cc9f701321784501409983aa06e42258d831a362df43328c53053a0c1c4fb8c1905c201dc3458c5b132a22846348c7113f213bc4fd85390a6a281450088fd0112273c4ad836d1c3227cc4fa8b9304b222044e886571a4a22b45b280a703a60c9c04c81b913ee27e4152815b0572280a04cc9ff1ada235c4d287db038e058c01f8b210abe02643e082a50e8624a456080b11aee362c22589f71b56056c299852d0c5602ec4e18ad110c625846fd837a83ab27ec29c8535140a280447e8089139e256c1b684910f0e02da0dfc18d0a8106e64fc81b9037e280a0dcc9f713f2022468d8b7d0cca314c14e830718320b8403b868b18b626544508a010a6a281429c89cf11fa0c144c789a51ade138c2b289f3021a31a463884ef13f627d45c982591102274432b8d25051e074c2bb85910a6614b44948327158235dc4fb815b1b5638645028a031bfa2b6c431862b03a2075456881b8864f346c4fd85a70cb21b9460243058a6a02245008539140a273c4fd88fd12b60db42488787016d0b8e148804882b327d43d685ef140a26944e788fd02b21c5c1a9427193ea23cc43683fd0c722c92129c9a112c6229a030c9f51c1638343ef8061126a23ac2ad40499bde09c407882451bfa0122098c13104a5079e36581e6821b27ec50289ff11ae21d408687db134a2c8417142199b320c1429088a304322c72171c95b0dbe0dc439088a50ffe2d3c34f41b99bd606e20f3c2e31bd6043a0ebcdeb059d064655f86088243237c30d410f86c60d9421b897714421abc19381e6821b27fc4d285d081f702c44bb8a0b06e902261438a010a6a27cc4fb815b129e0a0c15582ad011214e41c940898a7230640c889fb0ff2075c500895b0a6a281447e8e191b0616d46498d1b16fa1994629829d092634c4349830713ee0a1c0ad8283055a0ce42db8acf14360edc4f989f511022e4c14d82af129e319c4fc81d31bfa280c6d5825906522e1c69280c9014e02c40508977077614ec2968af9049225bc1bb812107421e6c2cc80fb021a15bc044840d180a0cdc087439393ea28144fc89fb0db2190c2ca88fd12b614ec3e583930af9064629c8191055227da0c8c191129e27da0c8c9f913e627ec500895b0a6a281447e8191050e27dc0ad8283055614ec1cb41918a72064415489f686f725dc1bac3bb01f72b9429d80fa832314ec0c8894f13ed06460eb8c530672319c63889f91926346c5be8665053a124c18385b7159e22844f98a010a6a281447e8a031b560a1c4fd89f7183206440ad81d3108e0a0c299852d1a4a0aac14d88ad16ca0dd446b85b515f227fc6b78b1706f50e5e4218642872727e443d844908ed0dee22589fb1402256c70c8dfd140636ac4f98deb059e210c420856f15c2122a1bac9fb1402256c70c8c5304b21fbc4fa8dfd140a27cc6f587f9041603cc57c8843074220c4420848b12ca0bcc2e989ff10da0b3a0c8c9f703a6056c60c8b7d06521fbc1568a43009e14a4274819118090a7e4fb804f055a2b1c0ad85330a5a21445018a3509d22d4420341d783ae14d45028a0111fa14d450289f9053e280438589a70a76263a14fca010a6a))) (q (q (ReplayFast.packedGroup 6 0x34c429c8e19026e2c4407440f1940a03c447e8a0081e30294502804f01e226ac3038dab13da224469885391c32011c68e8c9316fa19944fb8c1905c219845c9825913e627d4440894d0b6e2b3c50d8a051356092c24988a11b0637f4501804f140237ac2ec8c0502b2074c1ca8d250666039434b81630162382c70687df021a12bc1c782be81e3044c0238d1d19262df433289f718320b843308b9304b227cc4fa8881129a16dc5678d6f180a074c1ca828f01e602946c1824b09262284271869702b234942d388dd1aee0bd41dd8d8b073637f45018a05009e28046f589a71442276c07885391c3201241228291062a1b0411c85a11c22382c70687df095e18341c78a7d1a620b9c26e830308962d440bb411393ea27dc0238a0513e61e7450089a712ba1bfc339885b0bb216cc13187e10b3e220c1d185c10bd61cb44a7825d13f2156408982c882d726c44fb40df934e037c454404793ee280c50289f3008e07fc55387130e2a1c2c4fc838d0bc2145409e82a513ea2bb40ad8209052a0a340c889f702b60a94501813d0a2a1fe4502804f073628044ad88fd09c2218c3d086ed05be030c16a886b0a921114226816a832327fc46b85cd0e121192023c0471401032631e80c882c7324c5be866513ee3064170866103a630142948aab0b6e2b3c4f989f51726056444083951b562cac69380e5026d01860ac8d2701ca36ac09b40478ff228144fb8a03134e256c47e86ff09c2276c1d88163008e28143fc8539145625bc47e874f1472386450189a713b6256c4fb84e10b6a34c46498b7d0cca30641708661049637f40e980cf04b22aac2db8acf06420b04030416393fe071c43c89f313fe235c2e6856b0fb627dc0ad88fd12b6269c3fc85b90f762a6438482a1104a21cc20c89f505ba20d4581899281d3324c5be866513ee30641708661180a14a455585b7159e360c5c98159072a349c0728b2b016235dc548810c81932394317406199262df433289f718320b843308259155616dc56789f313ea22045c98a0511fa1bfc4d3861512b6360c6f5806111fa256c4d3804f13e6161c3ce8673079216cc35286e30fa60adc2b8861280c330140ac83951a4e039459580a101620edc12f8dab026e04347058e0d0fbe282c49a88d70b9a1f6c0e383890b721a42023c9f71406281402782e709ba01840ff8aa70e261c5438587ff13f2145409e82a505fa2804576824309e2202423a815b0dee027c02384ad08de274c4cf8a39102620543e987250e4e076430840618a7228043fc8a0513e6256c51588fd10621bfc03089ed009d01864ff88d7104a16041c4404f809e07f4030404f809e03a40648579140103a6064804f006227da064c06103fa013c064853b00c207fc4858a008193018402789f303fe281406489fb14021f6c44e895b11fa2ce41c440c980c207cc5008a0313ee074c6c189ff014a03a46b78c9316fa199460c82e10cc22e0456780d90f4627ec2da8d311a36013c4fc85c518ce093c249869309c61a5c50285391c3214ec03081ff134e2be447e89db0f8236ac0868a0b01922c7c55580cf04b105664fb81d318323014649894f0ccd04de6c1827881d3018413f806103e614e40308a590a7614b42998a05009e280447e80e881f71ddc58e40f39b0602943d140ed98320ca44fb40bb83a62e1a04cc3a10f3602ea027c04f04fe0182027c9fb0b6a2df43328c53053a346c6498493060e27dc60c82e100ee2b3c45080991a62286c1db806103e6319c62d8c7113f207f45028dab009e360c50089f312b623f43fc853b0a722be41248e1912de0ddc5098d250192029c058810d0b32282c3cd80ed074230140e989be8177360c50f4099940627dc26e804f089601840fc81fb06262df43328c53053a346c6498493060e30641708077159e22840f98c6718b631c44fc81fd140a36ac50089fb13e6256c3fc815b04ee14ec29c8463163a2be470c80f3041626346fe883114260bcc69289ff1ade22b45b2828f03ad025636082e2809f018413f804e811328140c8860e809f14ec6d58b7d0cca314c14e8d1b1926124c18389f718320b8403b8acf114201840f98c6718b631c40fe8a0513f226ec50081ff13f627cc47e895b10fe183c4ff8d6f10f6277c43e84e3009e03643fc83630a722be4124868712de0ddc6028a1303a614a406487ef1aee0e841b2879b06d60432027c06103fa28140f989f9137607fc50088fd0c1e21f443d89c713f6256c6d589f703f607e44f983130a7202241568453009e09f42138441012a0ac41b984d7066902564fb8b7d0cca314c14e8d1b1926124c1838c1905c201dc56788a100c207fc0f989f903fa2814500887f1ade138c6338c5b13e630140e985290fde2e1c69288ad140a27e44dd88fd0c1e277c43f8d6f131e27ec4ad89f71a3616d43fc8af90c5a03cc5018dfd09c224541d080951c1a37ac2d3821903b9022629c806103fe07cc4fc81fd140a28044dd88fd0c1e21f443d89fb12b60224158857c811301840ff81f313f207f45028a0110fe35bc4ff853913be36ac68d8c9316fa1994629830713ee30641708077159e01840f98c6718b631c44f989f5110209645c989d1108e0a3c4fd8d2513f2074c602848310de35dc1b2829d0926228427183631402256c0fe8a0511fa1fe457c824912de0ddc0868b0706d5) (ReplayFast.packedGroup 6 0xf4a023cd6f13fe043c17c86cb1c16011c7064031806227e44fb815b140d00c60018a050e16242c500402f82ba27da001ca05005e273c02489f7005e28045028a030006031438d81c7134a23f43a6888510f20c040278031140203145af844f04fe14e413a828116f216bc5a686fd076a012c04b808f00b628641d9889e80970a0406282c705be030437c8115001101260278a05140600bc500800313fe0e6c2278a17085e024401fc9f70a722de45a68059058d000e0178a05139e37ac4fb802f006228045028003134a27cc4fa8881183209645c98b7d0cca0b843308c5300ee316c1258d831bfa280c027803f140a14e45bc403f980a2d341af81d302b60a8c47e83870a5e221401f89f918d209544e58d27115a2d9429c8e190092013c50189f7005e00c401f89f9054a07cc29c8e1916fa199460c82e10cc2314c03b8c5b04b2074c1518b9313e627d4440835f180a31a44e58d27115a092c1c3852f16ca158404f8255027a056c6fe82b91a6203946d581371c162b44030804b05ca11ec0fb40499ada2d1412f80491a4e27dc501813d01ca237469885a709ba18ac1c88b291a3901266d58084807f00bc4fb80311402281400189a511fa2e4c4f989f511022df41af866518320b843308c5300ee092c62d825903a60a8c1c3852f180a37f438d82a70d42071c1d583010a7200fc4f989f50e5e1e5c3c789b5137217bc445888d0b5e25542ea881711ca18bc41488c4807f35b42718e1913e627d450288fd134a1a8439787970f1e1c6c1d589b513720a9c0e383011b561eb42f7888117262df4187857307ce16bc0c18d1d12aa175469288170ace239445687fd025e07743a38c7f0f6e169a001c02f140a273c6f5803f13fe27dc01780311406013c217839b012202544ff80a51b0635bc5c989f7005e00c44f989f511022df401f835f0cca3064170866118a601dc1258c5b04b2074c15183870a5e138c34b804f1406013401b80f306fa34c421780910a7238645a68c05140237f4187804901ca024c001886d1b560b3a04ac9f90a2a04f415281f3064a072453b838d013e018411182211205024e13682c70cb20954633404993fe35bc6c18d7705ea01246d58a0a80c3056c5a3812705860104114403f940a00bc50089f513e61c045bc89f913ee0a94501813d0a2a072425e816e805f37ac0178c9316fa19944fb8c1905c2198401f8c5300ee2b3c44d8c5b1402280c0308c0503a614a4539852f012614ec50289a513ee013c5a6805913860a1c0ad80c5055a360c29c844f076a0a0c70c852d0a6623f40ff87eb0f7e07d46d5829f13b6298421382e51a6201cc4ee84071ada24a4568833f01f9024e02789f7005e01845a68a0300b227fc21489ff050e056c15683b5050610bc0de87be80c327dc501802f018a2804502853911fa14ec4ae857d02d21a9435580ed13ee00bc0278a050a76280447e844f140627fc217839b142e081404884e1132500be4fb8095007e28045028061134a324c5be866513ee3064170866118a601dc5678c5b172609644f989f5110202ec01781d3180a168c69388ad113614bc5b2828702b6013c5a68deb0a76360c6fe85390a5a14cc4a78e1918ce23f40fa8dab014e36ac5be866513ee3064170866100ee2b3c0e98c050b46349c456889b0a5e2d946c1804f13da24646b6842b168a097c04288dd06b2024c2d340a79a62058c0728e0b1c1a1f7c05080b1126a18341c7825f021a2ccc35a8598812b253c4fc409384e61dac68e40859b0602c46bb8137021a362c3ef8ac880c3324c5be866513ee30641708661007e314c03b8acf18b62e4c12c89f313ea220405d802f03a630142d18d27115a226c2978b651b0627fc05286971bd635bc5a280f306fa013c5a6853b140237f45018539129e10bc70c8c6701220134698806101ca382c70687df1aee24d41c78d8b05ea2ccc35a8094809b27fc2178091050e2d3417384dd0606112c026817707fa02144c181bd0126017c16187bf076500be4fb8deb005e253c4fc402f940a14ec4fa8a0113e614e447e895d02e215f435280ed0a7238646498b7d0cca27dc60c82e10cc200fc6298077159e316c12c80bb113614bc07480731a6214ec5008d831bfa013c4ff8d6f014a10bc0d88697012203cc6d5802f021a029c07740ed91321d32074ca050a7627cc4fa8a010a7223f44ae80e9054e1d3443b82b10af903a602789ed13fd029e64989f71c16383449a8b330742253c63380ec80e734c41c24047926a01ca01fc53b007e281438589f9129e27da01fca05007e23f4500403f93ee029c01f8a03140a011c4d5804f14ae276c1d8844f076a14b429982a90f7e085c1728a970c92277420040a7808e029c50040df9a4a1892053ca0511fa25f437f404793fe27dc01f8a03009e2814053804f13fe00fc5018205085e281410980471401029e02c8a01134e23f44ed8b4d0331011e4ff89f7055a281447e895d01be1384411852d0a6626c201fcb7d0cca27dc60c82e10cc2092c64980471a3a124c5c9825913e627d4440894d0b6e2b3c45080f11ada138c50289ff135637f4501804f140237ac47e86ff007e25f44ed8dab180a05640e983951a4a029c45685a70d6603a44fb815b1b5637f450184dd0606112c40d8b51084e046421985391c3204dc7058e0d0ade2b4425580fa81d3)) (q (ReplayFast.packedGroup 6 0xbc403b8acf007e1da44e08a13011e00ec69888b1060e2e4c1788077159e1da45098b2b010a0e843f78b1b183100ee3d189770776058a012c427117e206424c840100e20094274402782c209fc64982770a5a14cc001800b03e6319c6d589bb1b0614d429c89f70a7630144588c53060e092c0e9815b051237f45018a35081624c45678387004e112c22784451a620b045c982f10ed2284c595816d003e103c040808f02de000c0058c5311620c1c0f98c671262092c567838708960b042278b9305e21da45098d83011e34c45958dab051237f4501803b007200b44fd8d1b0f7e16d43fc87e305ca28042a1805312b630643d18a23163625dc05887ef07762b9404c80a082df034408187651bd610dc05389770f4602141d087ef163630620b6c15b0006280c373846d0e8205b401c803313f60b1c3fc813309c207120b6c00302b61b9c1448a0305fe04a411382c701a228ca013c00302b60a2450184270fd627ec5008af90f8214fc0138289010227740e082e50f8e0342013c2c7004e00cc519822701a1058e6fe8021003a37ac56880a682c323f450040df983225dc58d87a301fa037a0aec9ff08620f32091c39b024502760fd807b075e02720acc00b03f20e9a0a8c0af0459035e58d80d6829f000c0198293140628cc06840f392760902066c8990dbd01964ff8431010e35bc14988690fba033468d828f01e625dc0538e0b1c1a15bc56884ab0eba019408281030a121c1a0a3c2930e8219a40cb4137800627dc1498a0307d223d427040098a762804004874c825f0a240068a5f00f604ba09aca0f133213240ce412f8146090208cca251471045659883e88227021c14b8509046503a607980e881cb29ec072410f8a760c52074c7e31b06043a032c8370c9e019403480cc80f31f8c03c400b801627da05dc23901d202ea087c10f0302360c6b689ff0f46096c15a8340821f35b414787e31ada27fc3d1825b05b6149a060cb1b01f901ce1d089610f3601ca058c9fb0b6a35bc54f831c811f34c4595808e8143028435780c101620c52074cdeb0f9d032e6b680e91b16032a058c239016237ac142410d86ae091a07ec0e701f7110c24a884681e306345c6826c81df141c4cc40cb9ada032a072c7a301c9023e698808f01262d0c3f140859a62233404240ed942600da072c43712ee029a039c0731b15029e5108267014d032e0728185019503a6698817e814f027c05381e081cb35b44ff89611676032e69880ca800714d400140858a862d0c04240d781ce086a067c3af03f629a2061c9f7170a1672060ce13047d02ee70983508163384c2d440a79c220d42050cdf11c01027e70c8244812f0edc12f409589c6097a049c3b70d2d023e34a8696810b1acc48340738d6635e202dca8113e501661b089f680a3033c4fb404d868a27d2025c00f0451012629d88f0808f1bec264840c80870e1c160403f959e226c160402f80b227da001ca05005e273c501802f1402000c502803f13fe21d42e489f9008e27dc159813d134a013c4f988fd0dbe0dc436b851b03fe1c8c3908301092217c42a584d51566014402187b10f020bec2a0853701ae030c25981a914d6217a023c03f005e28040018a0513fe21d42e489f713f227cc501813d134a23f436f83710a3626dc4d987210e4607fc47e89f50bde269436b88e9009a152c1768491031e239c5b0863d0bfe18043ba82ef0656254a01fc04713ee280c062804714022814017871b000621fc47e89bb0b1a013c2178a031336024401f4047808e314c4fb8b7d0cca30641708c5b060e01dc29c8e19053a280401780031bfa280c502804f13e627d45c982591102012c6988b79180a0d7c0e982a3070e0b040398b2b00b627e463489cb1a4e039404780850ae6012415289f6809336ac68e80a113f22d340f980491a3a028450288751ade35dc0f3818714f901260248d771af235bc53e81bf06e1012609a8deb0091021601785390d72000c50286bb08ee27dc5008161011e27cc02d89f913ea23a42f788fd009e10bc50182a503e61e0c3c380850732183c4d786df03a214b429980a30a8214642ba82d516e609441c5863f07ae1084235408f93e62804502802f13ee000c02d804f011e27dc0e789f313ea280c00188e9005e281450088fd02c21ae435d84770109023e2d7815b0df902164fc89f7054a07cc3c1878709d2053c1cc405b93ea17bc50288fd0e362dd43d685db112a051c53c898f11c60c0431d899d0eea16ba026c6d702a1012e4f6804e80932b4418b4047805e000c2bc8a00805f14ec0178a010006281443a874d13f2253c4fb402f940200bc4a789f6805f27e40018a05137614e40178a03009e0a1c50288fd13fe10bc4fb805902b6290c1da81ff0f7e14b42998089138e23c400082d110fa0f5c1e789fd042a00c45a68a3b124500c64ae8380805f27fc1cd804f085e000c50189f7009235bc6498b7d0cca2e4c4f989f5110200bc330803118a601dc567889b18b627dc60c8259017614bc271804f13fe10bc0488a01014a000c6fe80470006176c50289bb11fa27fc1cd88e9009e10bc4f9817112ba14e42be86a508ee1f2c3f38593116e0ffc4544047980a05644a781d31a4e319c5a28dab13da34c40728d770a7238646f58046809327e40f982a5071a15841f1809f037a05b4141821f043a) (ReplayFast.packedGroup 6 0xc009802d004a27dc0ad800b051226ec51a808708620e6c068802f0076000c0058a0111fa37ac009802d01ea10c404389bb014a27dc18c8011001a36ac6c185350a7214ec60281d302b60a246298dfd140626e400c81cf005601040308b3108da0c445c9874109c22a8c0e18c6700e2382c2448481010900ee01280030016280447e8deb0512004c01680870862034407a89bb073602944fb83191b56360c29a85390a7630140e9815b18a637f450189b9146a1d0401d80030016280447e839b02b60a245018099058e019c08281c10206018c0ef8113089a062c029403b9c1600ec09482c70332095403381050382040c0318b9318ce044c2268507026a01c2017c19d11960d1c03381050382018c089844d01dd004e0128003155214d429c89f70a76056c00582891406280447e802f059a033c03d86e708da1d042be80130132047c1638033014204ac0368a0111fa0a240e389a5161e15b418089fb095614b414184350eee042c068406d93fe10c40688109021616b428381490461004e001800b18a626ec017854d18ce301404e8b9305e21da4458830700ee14e451a89f7004a280447e8aa91b0614d429d80cf0dce056c23687410afa01ec091862901460b3400a80131bd636ac6fe8e0b00da023c00d80a100f2000c21889bb014a1d0404e8b9300161534633807b002a004c5548d830a6a14e44fb853b024623f46d58c0503a60a246298dfd137200cc05089ad01a2042408580710996132429985ad011a141c32283d3167e181a03cc12b13fe35b40e389a50e9a2c3c18088c913f63474649888903ca1a3c1128078811f28d44dd853913ee2aa429d80251402048c0178013002a000c04e80cf0dce01ec31480a302b611b43a0806d058e04a401d40799b320392038cd3105e21da4458830700ee092c4fd8d1b0ff21d3c345868f06ee01e2036c8fd0006056c5018b371086137405889fb00662be40138841163a27fc155848b135900be55489f70a7628040918deb0006056c04780711c16029c00c8033039e0284236812709660b0c05f80bd005e112c59b846113f6009c4ff402f8e82000c4fb80a1039e00cc5c688fd004a36ac55489bb1b0614d429c853b180a22c40058c53060e092c0e9815b1bfa280c4dc8d31005e002c09382c300021d04019812311fa36ac62988b1060e0a2421a823500da132430388c9172614cc17880770166021c4ff8d6d0fb621e44448d1d060230646498b1b1b322b3c01f80fd01bd00be4fd8d1b0ff21d3c01384e1061600bc4ff8aa300ee2e4c05280f518ce1a2c1bb869300f1029e0388e0b155226ec6c185350a7227dc29d8a351402048c6f580031b563014458800b18a60c1c12581d3051237f4501826d016234c401d8129024e270c16382c3010209541728c6713ba193405340df851e0392059c0d10212015c58487db069502c65018b51148a0e4201dca0111fa14d455489bb1b0614e44fb853b0006002c144802513aa181c0ad88f504da382c0918deb1b5630144588c53060e092c0e98dfd140628d469880b1003e2d3409889fb1a36319c2da87f9126213841f4868b17261a4c03c8d99014a27fc443803a816334c4005826d1162314c183824b03a60a246c189c3058e020412a823718ce286403380a79262113c5c982f10ed22ad41c382c100f200e4596407991620c1c49882f10ed22ad44fd8d1b0b6a286c60c8093163610dc3f780a70cae01e2038c08f155226ec4fb853b146a009450081230006002c1448a0308fe02640588a030006002c14489f7004a0264047848108f62aa429d8a01024602fc0388a0111fa056c14480190066073c23682ff0e8202cc095811f039e00cc5008289086a132c11a84270c4214cc22284ab0ff61ddc08482bd04420342059c9fb004e070c4ff8045010e10c406840b18586049c05082c701022d6a050c033039e0bfa04cca0111fa04a45a684af016627ec5b181df13fd023e554853913ee14ec51a80251402048c47e815b00060a24501873505860b943d5808f00060a245a685510aae24944fd408f80e200640e7846d0e82021411a83a50de102164fb81cf000600cc50088fd1bd636ac4dd8d830a6a14e429d8c051162002c62983070496074c0ad82891bfa280c4dc89fb1a361fe457c874f004e111c60c830b005e27fc6b78c6700ee1da45c980a5010e10c407a868b163603441bb87ef043628cc05a810b0cae2284157828f14f61e8c21b8977014e14b43b24071940626ec1728aa90a76280409180250006002c1448a35058e22fc222844d010a28d450189bb05ca2aa44fb853b1402048c32688fd0a5a01c2042c93d12d20fb2038c14302b6000c144899900a60a6c56f40538286159400182891406283c3fd811f156e067c52d89fa804b14d429c853b0006009421d8435086215744ff803b93f6280447e895b147225fc3a6845f034a09a2013c19d05fe28043a0869c804b2aa429d802502462802012c27f192609dc296853303f626ec6c185350a7227dc29d815b140628d4013801d0046008416f802513820634010801d0006002c6d58c53180a22c418381d31bfa112c2278d3117260bc403b803f159e00ec01c8d1b1436024c6f58ad1086e037c053403b888a113c2258003001607cc6338dab03a6314c01d8c7d04e6083c4cc82fe8077301445883071726)))) (q (q (ReplayFast.packedGroup 6 0x2d2429d871d0e3e006c0968125046e02bc4f689fb0ffe25443e081c300fa0d7200dc029006e324c0058c5318320d5c56e802313ee297457d8077159e226c49b80050512021c2888a0111fa230c0248283054a1f34509852f1692159429d801f00362b4447e871f0e3a1ffc4a482ab000a182c4f6807d1a360c4c01d8477115606dc0d9848e8077029447e871f0e3a1ffc4a489511b560aac002860b1b0600ec6f588771ade37f406f403b88f207640d9848f108100a64f689fa8047002c50088fd0512021c002803b004600a413e8277145d00ee0ff8048806f001438d80370016021c14489cf139a09fc461403793da013a014c09b011608b2013c133140500960058002804702a40a8402186ae030c03b8acf1926189c60281d301ad007615882ab055a20ca00cc3bb000d004e6d58b37006e0392004c023003e076c132400795ca1abc04f80bb021d001629d8deb000600244ff8aa9003226bc0ac80050a7228044ae88fd0afa1b14352808713ee056c14489bb140628d4218839b02ba0b5c311801313ea001c18887f91006152c5b889fb059a00e443482d101a215c448e863f0795001e50189f7140223f4002895d001227fc001839b010e14d400c86a1086219141fc8aa9135e05744cd84e1000e000c019802d003a0b1a003cdab14060014500895d11fa27dc27085390492000c0058c5316f2253c633857d183228d44dd800913fe004c5c980c30ed227d41cd80870a6a006435084310c8a0fec1fb83f9155226bc0ae82d71336268436186c9014a35bc649815b0512360c6fe89b9136a03d406889eb004230641ab8077159e0c6401f8025008a28cc02582ab13f6126c30c877b0222001a012cad104da03b40724021803a10a4490810914660abc13b8403032a14b42d687fb0f510076001800b0512230c17b80bd0f7d00660028a0112ba23f400489ff13ee26ec5018a350032000c00489ff000a280447e853912ba15f43528431130e0ec436286ab010e27dc1448a0312960b5c13183cd11520b140a2850907ee07ac00e83110ff22dc44fd81ef0a6600e43bb80d101ee143a00ec0030016314c00285391402257447e857d18320d5c4fb8b790d4a253c63389870d8a0a644dd800913fe10c41d8894b05ae22a41fc8b33126204346498acf070e1aac13182c5037607ac0418deb1b56021c0528d6f02b60a2429a8d831bfa280c51a84e100a22e4c0618769142614bc53d843700ca007401c89ed01a200dc31f80e50aea2b441558a32803b001429c8a0112ba23f42be86c9137600244ff80a51ade14d46c18dfd137227ec68d820d02420a3c02680e4803327d4009c20509c20142004c0051402257447e85390a6a2aa429d857d06f21b7a002ca01155226ec4fb853b024623f40028a0300120b7c010800302b628d4009802506ce007421a8a890fe22c3c06d85330a5a006200ec0050006002c4fb815b004a0d9c0048021003a2b4455489bb0a6a14e429d812311fa36ac6298c0511620c1c0e98dfd140628d44fd895b08be306418589ff00ee207c0308b931636039a012c0130012008400e8ad1155226ec29a853913ee14ec09188fd14060b7c0128dab0006002c6298c0511620c1c0e9815b051237f451a80390cd206244fd857d13aa1fe435084e118320c2c014807713fe018452981df00761da2009c009004200745688aa9137614d429c89f70a76048c47e80051b56000c0058c53180a22c418381d302b60a246fe8a03146a2adc0cf819d13f604ac33487f908be138460c830b154601dc633876900c100164dd8009138206340108023003a000c6d58aa91b0614d429c89f70a76002c6298c0511620c1c0ad82891bfa1d040098053140237ac47e8ad1000a15f401c8435166e2a243f88aeb1a62071c3a68027112221e468e8d6d06020794649894f06161a4c633807701ca1da4112400593f61fe40298a35155226ec29c89f70a6a14ec00480130e820014010801d1b56000c0058c53180a22c418381d31bfa280c4da88fd15a228e412484e118320c2c551807718ce1da403089a50fb6274c22f87c516c608041aa893906fe19e2030cd1b1162314c183824b0d1627046c189ff1ade207c1fc8deb1726260458d868f043603640724053946a2aa44dd853913ee360c29a853b004a002400987411382280c16f8021003a000c6d58c0503a6056c005828918a637f44dc8193031628046f588fd13aa2b442be86a100a623f429a80030512062c4ea86a10a721d042be89f7039a280c16f802102b62aa451a84351512132c0e38879060214cc1418401034e06b4075881880a727ec3fc84e1005227fc40f8a5307f203d40ef8b93130201c401dc23d18cd00a650088fd038e21e45b183010456069c141401988462e22009c123140100260128aa9137614d429c89f70a76000c6fe8a03146a004c00c89ff1ada00240148123140100a63a08319005a004400782cb001a36ac0058c53180a22c4183815b0512360c01782ff004e28046f5812913f6347447e80cd086a018444b8029099615f44e182c70a66109c5c986b905ba020412a844505e2324c0688c6700ee1da401f8225020e0392004c01913fe000c009802d004a14d44fb815b051206741b38a0111fa269458789fb009606ac0d78009050500be0e786e70316020411b822f04de28640a98acc8033) (q (ReplayFast.packedGroup 6 0x19407f85350a760014500808101fa008c30a8097023e0a0c2968165016a03fc00185350a760204004829313fe27ec21f803901222194013811b00020b0c4fb8999122d047e0018039021d046e018813513ed02b649083d4804f132454a400993fe02344fc89f70a6a00dc09480ff00060a4c4ff808713f610fc01c81cb1246068c500895d0992034408f80050a7607fc040800313fe021c21f8027138e04341e980ad045a046c004826b0b59047e29d80cf00dd03fe0ad89f68037023400d89f8818f27ec4ff82d501fe04ea026c0050099021614981290396248c512808480f701ec063411d802a04ba029c1fd00a504660a782c6822713e44638a0481d706d407540d78676000a038c0d700e22812086c5030219043e14480d080e70ea4039401b8006006c50240cd83f6244a046c00b0aed01f60f6807d069500ee2a2823b06a9007e14480870016007c21880d103da036c08e81410076141c2d6407385ae2244454406f940202040028615012e1a842be803104c61b1407340358a6a0a2414180b50a5a05940438431001610a4490808d006a27dc37e84c9069e0b5c1e08a03045e134407d84a50f51016e60c802503d100fe60c802518a60d5a005c00b000500de0058002805f281429a89cf021e1aec4e782930a6a280447e895b005e00fc50088fd0d761aa44e780250a6a00dc500895b11fa1aec35c86a9139e289401282930a6a2d8c06689a50fb60dc40ff872309222b54464836915ea01cc1748a03097201ba01bc9ff010e016c01b870f097a095a01bc4910ea626bc4ff852b010e10c42988123133601c432282c70dce00da01fcaf914061f0409e803f03fe1e24248877f0e1e0984174883d107e07c43aa832f09e223ec4d1410f93f200bc500401d803a2812009c013140902160428a0480430084502410d939a2812045c08b140900160028a04821704645024107819a2812082c5af1409040e2b98a0482032de450240fd846a281207dc4c1140903de18f8a0481df1c1450240ed94ca2812075c9d71409039e4a58a0481c728ac50240df95f2281206ecadb1409035e5258a04819f275450240bf9472281205ec645140902ee2798a04816722f450240b18e1e2812057c81d140902ae3e48a04815311dc50240a788f2281204fc87b1409027643c8a048137262450240998e3a281204bc71f1409024e55c8a04811f21dc502408191fa281202fc9a1140900fe3e088fd139e289401282930a6a1b7c30389ff0aca292c21889bd00b6049c091854d133601c416386e70a3e0104161805f162900de1fb83fb007e00da03ec2d70b350126001815b009101e6461839c80e7241412b820280df04f4115406b8922281202fc5650e0a02f43a4405b852604a42a7850513790166068863f018d00fe0e782930986131437a82510fd900de149815f0aa61022017ca0511fa00da00eca010a7614e447e802f0afa05d4421852d0a66004c4ff8431010e0a241d889ed089600fc03e89fb01560d6c57c88411062013c16b8263115210a402c801d0141013e406805a807f27b4191804f0a72006a017c95d028d001e6fe80068027004c47e8a0080330aac3d68990802701ac4fb853b000614d455c80530046004c0ad8048802701b429a853b00a627dc43a800300d62ae40118a5d10f214e443b808b100a306457d80050c2a253c3e68c930016314c1838077159e14b429982891b060ec45c9805f08961114211803f140637f4009887510f214d400185390a7627dc03588771572022c01188051832253c633806d00a6297457d80050c2a1f3402f844b1406002c629830700ee324c01f844517262b3c296853305120ec40ad885905063014050829b163603ec3f78019124600e409a8a99034e06b457e850d0ff61dc401740199bfa0064500401393f628040188147180a02845a68a971046138401c8b1b138637ac0e6899905062bf407d87650a1a069c017801300de35b202fcb9300da14d429d805313ee21d4001806b1572008c52e88790a7221dc045880518322bec0028615129e1f346338c930016314c1838077159e226c296853305120ec46fe805f02b6216460280a1163603ec3f7852f00e610d43f4842680e70064500405f8006002c14480531406017c6fe8b9313ea324c6298a5d060e01b460c8afb00ee2b3c44d8d8313f6347421a88a1140200c460280a1169a2a5c0a3815b00722c6c4e18ad11bd610042be828301f6193c0db82ab0026028c2ba8d6d010e00f200ccd1b100a36ac43a8d830a6a1f6c4ad8a2b147225bc0d2861d020223544468887106235b46cc8d3100f203643f187a300e625dc00c406b93ee14ec29c887910ee01ac47e8a0080d7000c4fc806b00622802035c94f0602021202fc003010208dc035805f0c9d022e00284790c29021650081470b5d01e64fd85b51a62346c6c18a1b0126025c05280e280e7346c4fd885710aa0dbc1a0807280e3191406e870480db074c4fb406593fe141c119814b07a501864ce8a0480b7016c30c4053940a07fc0f983ab000a27e2028c6a902d20122026ca050e36008c1cf864480930a2422a403d851200f4063403b8016021c218828903da034402b828a806f28140028a0c8047008c502402980ee00fa011c00516cd007e0548a2c803727dc0ad800b004627dc0028289010e280447e88c30092) (ReplayFast.packedGroup 6 0x10c407a8009140200340138019000627fc043843113ee003c5008081001a009c00b801107be0f0a00cc7bf003203b416183e30ca5005605e88a9131e006405c81ff003a000400b83c31486116c4fa803d002900663df800301020a4c4c7801d129e27e45218081131e025c00189f5007a27d4040898f00060064350884f013e1ffc2b882c5017e06cc3b1401d8102256c1b68787016e01aa00ac0030526263c00a898f03fe27d42ed802301160a0c2f6814c802b27e44a7836d00d50046000829301ee02e4077898f0f1607fc0ec894f14860a0c4fc89f5055600f453c400f800627fc0438431021e36ac6f58a010016314c01380091ade360c052801117262e14183824b0ff2042c00789f71832005400b8021018601d403b8043140637f400e8309017203641e783d501060394283850907ee15bc5688777146500765008009004e000c4ff84310ff2003c00b801500ea37f450180111726002c62989f7183200845c283070496030c03b804301c61f0408580bf1b06021c0878dab12b637ac14984610a6614b408b802513fe000c0138a01001210c43fc800f002e005403a8dfd140600445c9800b18a627dc60c8021170a0c1c12580c300ee010c0858d83010e043c6d580811bd604ac094801d017a0b4c4544025804a1bb400e83230a7e09dc0154025810227fc1e980bd1152141c16b82d313321b14575401d8a5a14cc4ff80a5000635bc1fe8429021228cc06b827704f6039401a80d8801f009c001829313fe10c4043800b001a1efc032810f14020204004895b01c602fc08587c113ee00940058c5300222e4c5c283070012280460c80c300ee27dc010810b001a1efc125800313fe021c21889f5007a360c08780f51b5602041498027005a0aac15289f9000a00740028a0101c61f0408589f5000610c4040895b010e04ac09382c3059a194c051800f013215d42f685fd0bf215c40578439065a03ba007c12913ee183c2d8800f027e1bb40aa8428803b033c11b811300ce00740218a031bfa0a944fc82af053627fc0528a0112b637ac6b7852d01ae039406c806f0fd100b650089f7021602fc3df8003010e10c408780811322108c52887870f0600b409382c3023900b6040800b00060a4c0438403046e00b4502828904fe2754011402d814202ec033832316d9009623085330a5a045c4cc8a03154627e40158127004a0b0c1ee865280570014500808112b6000c1498403019e06842c686a50d8a1aac04b80ae804b003c05e86a08023000c4ff80870862043c500800b001a0a4c01380090ff2033407c8ae701c602fc08585330a5a1f044fb82ad002227fc001843101720f540b58a0280231efc161806500a2049c597400f817a01cc464400d940227dc040800912b61fe406f857d0f82011400480030102256c2be8025005a27fc0438293086203441658027006e05f40bd87d3009601a400480370fa605ec0be808112b6000c2be8011001a22bc01682cb0526009c4ff86ed009a000c04382930862004400688af0ff2037c3e0895b14060fe408a86ed0fa60014040857d004a00b4068856501de00bc02f87d3000a256c0018a0301be1f043fc896f002200344578025005a021c149843101a21ce4007809b005600140018293008209dc29f4041940a021c4e688c280570b1c519802b00820aac44b851f0386203409f81e2805f00bc04480b103fe20ac461804f065a00d2026caeb0d8a02ba025c9ff086202f402680af0d8a1af4577803a808b27e44a785ab0706000c18c805b007e2ddc4fc84ef18d20094629830b0ed22ad40218c0513fe021c6f58a03027a253c60c8dfd00121fe46988011001a22bc0e984310596009c6b780a5018a14545c9802f01a62c6c0548dab0fde360c32b81b101ca382c70684af054a095408c4037800a00244ad80031406037c3e087f912de02042be824900220034457802d13fe021c149843101a21ce41658027014e0224075858d0c2a0f4c3b0807100c2017c37683ff0a4600dc16b87f90d721a94108894f03360bfc19e8129101a046408888ec806f0b140dd81eb022a27d42ba834910a6234c0644027873627fa004c9ff0736009c02a8003006e0a4c4ff89fb087e021c022806501fe14d450080090072040408789f70a5a14cc048804a80ab253c4fb404b90ca18d409a404583e6009e00189fb13fe021c21f8039021e009c29a89f900062804040800901fe07fc4fd8a0113fe021c21f803903f607e43f580c70096001402282c70a7601a405986148097247416880ad0699009e29a89f9000a00dc00189fb1402020400480ff052627fc043843f007214ec0328027001a003c08d88970096031c02288650c6a0b1c033806300d2077c45a856500e604ac464807d01ce1d042d681410335009e001829313fe021c4fd843f007203444fc80fd01fe000c01b85350a7627e44fd8a0101020a4c4ff8087087e00e42e780a300ba03cc01b89ff0006173c02e80a313f600e421f829300f60b34043806501fe14d429d8a010102002415580b501aa27d401e852d0a6615d42f6811f100602444f4886500ae015401385ad0686068c0ce82d712ba265c07d87c105d6280a08fc9f90102000c01c808b006201c4432813513ed03ce14180230aca01c41ed80f28237000c149803901a103f60018037052627fc4fd843f010e))) (q (q (ReplayFast.packedGroup 5 0x8e29c8a01000e00da008c5390022001a00fc51500090076002854d0005006e01c8002803300243ed8a00802f007450040138526000a007c43500050036003800914020104015803a8017280400d80098a720022003c9f7129e00164fc85390012001c0028a010a7600ca003c01f13fe008c009812b000e01144fd40078006007c4ff8013025600946c18dab0042009c0118d6d0762002c629828900da27e40028c67166e14e46988031180a04a44588a011bd60114183800f003a3474649853b00a627dc60c830b02b601245c08769005210b4296853317262b3c112829b002e2c6c00680e9008e1f8c3f7843712ee001c00c80ca806314e4500801d0a7600c200fc003086214e40048023002600d41d8803d0a7200240098023006a049c44b807f13ea007c4fb403d95ce27dc00f89f4806b04ac02289fa803f14e400480130256008c44880350006007c29c804313f1007e29c8009002604ac01080231122021c218828913f20014093815b0caa00e4500804500b2007429d80530a8a00f40b9842d099a17b42ca81cd003e03842ee8896808b280400e8b0e80872804007c535001d001e29a8006808314d45aa403f8a6a0412009c535002500f629a808a800b14d4002403b8a6a041a01bc535020100d629a80e6806714d41b8402f8a6a0372016c535015500ae29a806a804f14d404e40258a6a25ca011c5350125008629a808e803b14d4040401b8a6a25e200bcc190186301400b4019874225840788a9e802f27dc60c81d30181005635d81388023280429a800f010200244bc8b5514062214029832f13ed003e0048b55010225e4011400d812a16f40ab40098a6a14ec00189ff010e009c0048d6f0016314c00780330072346c0068d83014a28044ad8081086237ac008801507fa0fe42148ad104da006c0468c670ff209340858dfd026e27dc60c803f172624c4010868b114203646d580e4802b009c00189ff08622804040800912b600340058087017a0f4c45482d70a8a187c3fc80e3017e0804362803b0cf219f427283bd0cf61afc00a87870046043415d82b70a2d00564fb894f0d7a27e40b3817907461a82008c9ff025210a405e89851151003650080270022000c4ff8087086202f42b281590526002c007803300e201e400680ef0f7e02e41ef83c280230024040898f003a000c0ff801105260a0c00a80090102263c00e894f13ed00564fc86a1012e026404f87ff058a27dc05f81d9036622ac2f34011801228043fc810a801f0024500895b0102003c512857c801f003c00189ff01ea10c450080810012256c0068293010e009c4fb801513ee003c00189ff010e) (ReplayFast.packedGroup 3 0x464018015006600e4174801d115e007c0e780110a722b2c0044011802208aa00fc0130046005c0058172802b005c3194007802a001c01887c100761d0401b801f10bd00564fb89fb007e006c007800d05b2009c01d8741003a225c06d8036800b00144fb40078a7200945008015000d00fe0118539000e000c29a8084807b14e450080070a6a040a01dc539140200fc0034039802e004c0058630806f008c0088347000500d600b80110016274a019c025140200cc004402f8a72001c0178a00805b00b400440318d76001a015c01f09e10016501813d000900a64ad8a00804f1ae4003401f803e280a012c041000d)) (q (ReplayFast.packedGroup 2 0x1600280310011001600680270011000e002800f000600a4000400393ee000c51280088007001c00980170046002c56a8002801f001c01a8000800b00140178000800b00140154009807a0002003c019000327dc00289fb001e006c01f800713ee00144fd801b0002004401080088023004450087d50011) (ReplayFast.packedGroup 0 0x60ba4002802d0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004008000000040000000000008000010088000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004008000000040000000000008000010088000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004008000000040000000000008000010088000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 91, 100, 123, 174, 207, 218, 230, 235] 0x84004008000000040000000000008000010088000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
