import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35462855)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4561234)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x10e18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8569236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x117195) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102159) (leaf 0x1ee3cc738e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43684d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x108133) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141d9)) (.fork (leaf 0x1021e434839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10714b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762cc4d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x139842))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb6565234)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45a899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (.fork (leaf 0x1aa334648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5702e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101163) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10e1f5)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1c631c61883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d452895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba56d236)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1141dd)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x11018f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b44682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1161bf) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1131a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1c43684d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4f01e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x12e25449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c631461883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2d452895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb956b236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1d638c658ab)) (.fork (leaf 0x14227c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436869) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45683d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16626c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be36c678cb)) (.fork (leaf 0x19a324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x85)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbc5712e0)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1181dd)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc3d802fe)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x10d1bf) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4d62234)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xf61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x10f18d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de39c678c7)) (.fork (leaf 0x19631461883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xa213c2684b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb8d6a236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d44c839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181d9)) (.fork (leaf 0x1021e42c839) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239471865)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8b1) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722d459895) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xf61b43582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3ac728e3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbbd702de)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1151dd)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45588d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11218f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15429845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x17e2dc53837) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021e434859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb5d64234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1101b1) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca31461845) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5683d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x13625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1a233c668cb)) (.fork (leaf 0x19631c61883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1dd)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2f45d89b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee1cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466891)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d18f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x2023045e8a1) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61b43584b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722d454839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439833) (leaf 0x129822))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x111195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1de3ac738e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45b839) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11a804)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc4581300)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb60b387a91199042e5728b290215023604685c715c90bae7308e7482e73b540b98ed685bf3dcc16f42e995ca0a4408542e796b6136a172c70d15d90b8e1ec84d485c32bcc2408342856f0adc7be42df856e3dea16bc2d715e90b764e789cd16110b6e5518a9b16110b664e28afa85a30b443d98af885af0e5c5a88398859f2ba4240828685773d9c2788f68856f3ddc0bb8f7885670a0c53542b1913a226c0ae41d383a62ba2157c94f12310ab6430886316110aae3ec8afa855303e40b342a7880e2d4420442a5825e059a151caf310a509361268af485432bdc44a8945123d0a7e450815c811b02342e48aec853b0bec17b8158810b02142d48af484db0bfc136412b91be04ac472429b8faa237a134c269168e098a14cc8e7172a2392143c1cd15d10a165408a8507250a0e4c1898502b90a06432885f02cd09fe49f8947161109be477826e84ef24a44918b08849b0934464826f91e6059a136c2fd02b1096e089811502c909563d689d11341093657a88c5025e2322124c37306e205620f4caf710fe07a2123c3c715ee21fc48d4243869a0d4c0b2423f9f323ea20d7c1af1ba908ee0d78dd2847306bc6e84237835e373a11ac1af1b9903ae0758ce6846703ac672423181d6338a117c0eb19c108b60758cde82f705ec66c422b82f6335a113c17b19a908860bd8cd2843f05ec668417d82fa32ea10dc17d197108660be8cb6842f05f465a421582fa32ca109c1e318b108460f18c56841f078c62a420d83c6314a105c1ab186d06d60da8c26841306d461241c5838a30620f3c1c5182d069660481e7034a2fea103c1e717ed07d656e87b683e72b842ba41f195ba157a0a7cadb029d07be4958af683db0b3c3da8af883d71f5c4df41e9928a24520f2c16b0b4a222c2cf41c782162b920d9cde70fb237a20d7cdc90002372a0d4c1c915d1067e51d8ae900aa2bca0cec07f00f506664c3898902b905f6657816d196105ee6668ccf02c72ba40b18aed0c9a2bea07bcce919d6066457440eb99b605c466e40d1990603ac642400b801632546418c8501ee002c0f081e3192a03446248c5918d6002c64b8c7318f903de62e8b3118bd03466428c83187e2cac620400b83d203440f18c5b03c231340e38c3d036a30b407b817d033a067c0d4817b00163e9c7d28bbc8017002c5e5417b82f62f620d4c1af17c5067e0d48bf0833b067c600417d82fa304207bc1b3183d03460f181e1035606d40e28c6f18e2317462f8c591892312c61f8c411872309c60c80f7034a06745fc8bfb17ea2fa40688be681ef30246018c0501ee07920f4cc731901079e0f38be502d22f9a0f3c19d17d107962fe8ae483c7313c0b78c5083c306ac0e38c3a835707840f181ab034a06746058c0d180a2fe45fd8bf517d2033c5f341e3838a306a0f0c1b51851071e0e381c5036630720e3c1b5185507166098003182906d6610816b184506ce0be81ab181d05f60cf817d17fd067e0d4819f17dd06a60d781a917c106be0d781b31f4a3e8c5dd41b380162f220d7c17b17ad06ae0be81a517f905f60cf817d17d9067e0d4819f17bd06a60d481ab1f463e845dc41ab80162f1a0d4c17b17a906960be819d17d505f60cf817d17b9067e0cf81a51f423e7c5db41a580162f120cfc17b17a506760be8bdb033a067c7ce8f9b1765067e0058bc0833b05ec5e7417d82fa06747cf8f9d176906760058bc282fb2f440bdcadf1799002e56d8bbe801300245b4800a82f300245b3800a82ef00245b2800a82eb00245b1800a82e700245ae800a800f00245a5800a800b001458c800682e3001458b800682df001458a800680070014589800680030004588800282db0004587800282d70004586800282d30004585800282cf2b8456e8b0482cb2b7c56d8b0282bb2b745708b0082b32b6c56f8afe82af002c56b800882ab2b3400541519596002a0a6cac70015051e529800a828b2944005413b949a002a09cca4b001504de4b2800a826b258c005413392be002a098c7ed000d04be3f48006825b1f9c003412b8fc6001a094c78f0015048632f8006820b197400341018cb2001a07fc657000d03e62ee800681eb176c00340f38baa001a078c591000d03be2c6800681db161c00340e98b06001a06bc581000d034e2a5800281a3151400140cf8a86000a066c0070a820012064c0070a7e0012062c0070a7a0012060c0070a76001205fc0070a720012056c0070a6e0012055c0030a6a0002054c0030a660002053c0030a620002052c0030a5e0002051c0030a5a0002050c0030a56000204fc50900110276283800881370bcc002409985e2001204bc2ef00090256175800481270ba4002409185ce0012047c2e300090206170800480f30ac400040778556000203ac2a5000101ce0bd800480e305dc002406f82e60012036c171000901a60b6800480cf05ac002406582760002031c13900010186099800080bf02ac002405d814e001202dc0a30009011e05080048087026c002403180f20002016c075000100ae0378000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x89e113822f036637ba117c3ab1bf9089e7028e0a8443088411381b31bd9089e1d58dfa8443381470441af835e08841f98db884430ebc6e342178476085c1f98db6842f0ebc6e2420d847208341f98db4841b0ebc6e14209846e08241f98db284130ebc6e04207840e08c40e28cc5044d081e07b8cf083cf079c1178221042e330a0f3c0f719dd073610681cd071e08240f38207076112a63208aea894b010457143c79d723adc1e38eb707763ae21e3c1ef15e9064e4ad8ae5078e255c579413d82da064c0b0813c894700043e9879a80f705ac058808b00f500260048ad484cb17bc35a81e484c3098459e8264880f2be40498099080d042e085810e854f0a9c57c40af82de02ba250c4db15f9127e2698afc893b137457e449b8e162bb224cc70715d9125e3708aea892b1b7c57544938e122bb2248c70515d9123e003879087270e4c57a448d80021e6a0bac17514b1122e4d08af88913270457d448393922bea23fc9c315f511ee0bb8ac088f326fc57d4477938e2bea23ac85315e505e60bc851e81bf037c57142b580020ad2238c83d15e111b642d8af288cf247c57b4465922e2bda231c91915ed100e2018af888c305b409e439187222bd21cac39515e90e5e1cb8af487370e6c57a439987322bd222fc1710ccd036606c8ae281c7038c57140db81b62b8a06ec0dd15c503860708ae2862b0c54578445d82d200ba0e7c1cf15d10c4e1898af08817102c57c440188022be222bc40715f110162028af88397072c57441c183822b9a0ddc1bb15cd01ae001806a836f06dc57341bd837a2b9a0dfc1bf15cd11460b68628889f245457b434186822bca18dc31b15e10c5e18b8af0889b268c57c444b934a2be2223c9a715f1111641a8af0888305e4567443d90722bc21a4c34915e50cfe19f8af2886f29c457e443580122b52219ca6b15f910c636e8aea885f29cc57e442d94de2bf2215ca6d15f904260848ae4820f041c572442989aa2bf2213c60f15c910960b5859e8847182457244218c222b9210cc60d15c9083e00485228083010457341c58432083c6518ca5193632646398ae302362b946418c8918ee071462e8c5f081317b457b420f841e320c2048ae318e631dc0e28c5d016e317a193ce8d064e3a3a0dcc1b915cd107e181830502b11066574819302c206a2209caf712291046574815f03ae074a1eec3dd02b104360868ae487630ec4603420f841e323215dc2bb1ed9103615d8f6a8813083c647438f871e30ca0e6c1cd18850ffe57587150dc10ff67a38a3d1e910d5671e83551c7d0fee6b887191ae50fe674688f51d1d0fde4a48ae487eb2bc418a8093062d0fce6d7828f1b590f5e6bf8d811ae235cc6b28b491ab90f5671e88671c7d0f4e3818aec86330c6457843d195c6036c59680d8879f24ac4938af105f20c521e6c48315e6290c57d431d95e20c7458e831880af015c2b78ae483a3074457443cb94f629e458443c991e223b458443a795c6038c58e80de852712040c28448851f0a3c1498aed0efe2b921b0c27104c10d1613882610423081410181588417171430441e3874e23d457a41e1868a2bca0d5c6750cee05720bec1690aa105ee57586e516fe1b82075caed0c921c4c38340e79116221c0ae40d19c7a0d8471f40c395ee24645d1891480170f241e580eb02f606d4665817d0422082c00581ab03c2078c6558c99195a317463980d118ba326461780c315c5034661b8c4b01a2317c62e8c9b193230fc62080e70bea2b92068cc59188e315c6368c7d01a23242105c20b18ce31cc63d421198e6084463e8c93001632b21e5c0f719e90f266838cf8843703dc67941b584360f241078c93036a084463f43c99952083c6468c83190a329c64d8b331931083e0da8c7318f507160d28c62836b06941058c68834b083c1e483cb036a07141d881a487970e3c61a43c9839a31121d8c3c907622b94601856f18090f265798ae9180a016460143b19806015c60243af9b76001c6de43ab9bea00146fb43a395ee3b244a58ec686fb0e8c1be8af91e7e28a479e43a395e22b9c79e84731e7d0df679e83391e7d0aee15d8f6906de3d9a15dcaf905763da41be8f6685770aec57e439d9f1205e47c542139f2200247c94211841631b410981cd03c23122105c211073a0e3c105439d839a311a1c7cc2f15d630c40428ae2836706cc57d438d95d2076c0248286839b30fc0468c4083932ba40e4806903990e2e0b3838982de05921c3c7150e260a021c2cf1d08263c7a114c163011a1c04114438395f2268c5c889a487030da41b1816486fb13ac1b78af886f3136457e437795fa2a9c4bd8a6a86eb25cc4ba815c86df2a4c575436d8ec62b8c573803f01b905563eb88e880af015c574413795f211541ed8402825304dc094815516110dae05c80bb02b10d9e1f283e302b10d7e43a887d02cd0d6e12183168697231457a4347933e2be21a1c91b15ed0cf678e89d51e3d0cee48f8af6867311b450e8af0865f0a44195c18104d10a7e451829e85773d9c7b482bb15062bd2193c90311fa059a192cb39039d0c863918b08862325fc4be815c861f0d0c579430d9a4a34ea185c8e916e6238a087c10f15c90c264668af4860f1064583430193862e4c4e342f59ea205d47a942f39e3a3c7c4ee89df02cd0bc65728111852a0442177c11115c9)) (q (ReplayFast.packedGroup 6 0x16462f285bf0849163e7148e30865f02d4197458d955225ec53a458b8f3a1f2424645899936046c64c458795ca16162f285e902b911c62388aec80a301442ab458392e229d22abc03308b903a621380e9084510c6514833915f104162188105092d0b0e57c82c3057a0d1c5098af086af0d5c0b245558516155a004caa5001103ce46f855511d203cc0b345818b8a237a2bfcf291e123c422bec79f09190df61be8a328af7343411b44ef89de05e20d2cc73034908fe041851c839b08fc02081cc8af3391c70d8e308a9f347c0ef8d2086172b9c0b2851d007214e214cc54f15e509be137830b05321f3c2dd816683f3351c6a740ff892603fc1e94009947e00220fbc1f703f205622bacdd705a237622b9ceb709a63ae22b8cdd703da37622b7c8e901e6237a2afc7110abd15a657687130a7915962d2815c8247326c64c811f024605922b0cae50522041a2afc717161115767428e9a8ab73a6c75745599bae0b346ec4557832e097a16ac2d50569155657987cb11d204c423645539e02154678a8f268a9f1f5c51d846c83c7078c0b2454d89b2135c15b840d04360b7c119432f84e20cba2a5c7d10f4625cc24645498e2a059a154cae50b8a239409582a9084d151e2d388ce88e31c542de849285db15540be40ef8f5e11140778470849b2bd4126826f0b4e0bb22a2caf9142625a4299454388aa0a4a1a5caf50f5e2a441a5436f952a0dbc57a453395f2149c299452b8a562bb2166c1ed059a2bd21e6c3cd090211d22a0c7a7094514fe578845b007e0c5229ec649093504ee09d8147140114ee5068a0687bb13a41ee453995ce06ec59a81c0855b2b9c1fa851d0375049e1408721055904960938125160d062e0c5815886030c0457d453793022bea18dc317169e0c6a29acaf50b4a2a44266caf50f5e1332299caf9088e112c3d5863b02cd14c6492892d05b914be4b6896f02b914b63d1848c8a5716e438a852985ca2e0424943db92da0f6a293c9d113a6059a192cae9064a0a1a1eec36f08550f6e3d284a2873b0f6c1ee41f595ea2bc41668a2f03ea0e74519403795e200dc278452585820ad2291c2bf02b2050c1f081ff0a43058423041b7836e2cec0dc451d83ae076c0b244f195e20b2c235831489ab0a2c138818104d50dbe1b784f115f1066e01a819b08b9134e1df893315e90ab6156871b05010eee269892b07762bd2269c92f15e107b60f687b115e1133657a89270695038e57180e3164e0372262c08301bd13067348e7c897b390c72c44bb9c2e38b21d7ce171c650eae1d783aa896f35dc6c644b59aee364a259c38b1ac112c66a58d60895f352c6b3422d845a34ea07bc0f71a2d0fce67e8d16874703dc688423799fa344211ac22109aa3c3a110c2350442134c775423587463bea110c221046e133475f42218442131475442218442130474a4221844212f473f4221844212ec7354221841212dc72d4209836612d472241b383660fcc71741b38366082411082351bbd06ce0d98e18841312b410484b31b4912b625584b11b1d12ae1d884af1af10ec61c584ad1ac50e2e1c584ab1a990e2e11683b11a790da60008af30fa6216c40d879a845b087c1168d26843f03dc10f8d12833b05ac0098249033903de10a80f719fd00be007800d02d2014414e802e86c70da4436886f06c60e2a1cec95d0f890df64ae893a85eb2b142bc41e7958628c20a9c51d02a506960d28c8903ce0e746504215834a08541be8c8a85770bd415d44db85ea136a26cc4d909b5147e78d8f2c8a333c6479645139e363caa286cf191e55142e7788f068a133bc478245079d6608ea282ce8b1d41140e7448ea08a033a2c74f44ff9d123a7a27ece391c9d13ee71d8e4e89f338ec72844f78462388a0d7cd99035d13ce6cd81ae89d735bc6c144e59ada360a270cd6f1b09002e0058d3289bf002c69841a589be069463244df98c231e2109cf81042508ce7bf821284573e047c2421b9efe3e120dac1b51a35081e0da8d18801706d40058d1c838b081c68041b589be086c119822b038a06d466444df840e341226ec2071a05084e7c18212856f3dd415b42bb9eca0aea26dcf63057510367af840c85eb3cec17a44d99e720bd21c7cf37071d135e79a838e89ab3bdc1d1c4d31dcd08ee762823a84733b0c11c41739d8205cc1d18ece82e705cc76e44d3899a134c75d83a31d95134e0b98ed8899b3a94262ce91098339ec25ece670977395c25bce41096b38ac1f9c1b31c2908c66f28230845f378c11742279bc2089a1d5cddd044106ce11a83f30756376c0d98dea87570eac6fc43f39c0a381a0d7cdab035d085e6d48216841b369c10643af9b46082211ac4b3046a0ebc6d083f31b610ebe1d78dbe8967362c258cd75095f357c256cd49095734e41d8cd23045b343c10fc0f719f5085664f81e681ef0e7407b822d043e330464e821481ef03dc676439d990e0df66308c74839b2fd40e6423f97e60732109c23f04260e747c7421384263e5a11fc23f06fa0e747c6437d84263e5217ac2f51e9e0df47a242f585ea3d621c7c38f1e9a0df47a1438f85ea3d5a11dc23b07463b4a11dc1731dc108e611c83a31da108e60b98ede846f08dc1d18ecc846f05cc76d4231846208dc0d98df2846f0eac70042319c0a383a117c22f046206cc6f84231875637fa117ce051c19) (ReplayFast.packedGroup 6 0x3441ab407180e2102a31bc5e708250d26044863683c32bcc1a48b2303c119ce0b1845086bf38f41af8e3e8ce302d4571466f8b062be2336c64b08a119ae19c89fe8cd317bc0d5466786de13a421b466588e62b9a331caed153e1c5c24c46619b3e09f46ce41b5836a343468a4487890e2bcc51d8afa8c2b185430d81668cbf17140744051831e014232ecae3077200fc1e8465b8bfa067232cc1dd03b22c1a32bc8df1742238232ac2110c8211822acccf907e62b9c6948d2b0a9e342c11b450b955e10d2082c10502cd0ace3d080e7091907de00080a9042207dc57e82b315d914260cf81a889d73c8c1c744e195ee225423dc949089d1086543847a85a313ac2708d711ae635a46ae8b491ab503c607880ed084108ee11d82d0844f08ec284420d841a089a0dac1b51a5d0b46168850a84630b44781422f845e15641188e248c2308bc7104587845e387a243c48715d109f6573827d15c5098e3088af6817b179c05e82630522161a245c0bf091518ae054862a8c8702a432141eb83d62bea2b8c57115ed164e2c98aec80a302cc02842c385820b0a2a0c96d0a81194e2358ae683370bfc0cd425584aa2be20cec00d033918e60278638878f21b41c0886f078d173645085cc8b6b1ab42d085b5084900264a9800886370c6c57843db910e0f6a1f9c4dd07e509a6147877504d113162628ae2821b2b94044810c8c7f1ab431f459b8b362bb2217caa7085d1946555842c8c9f1ebc578455b8ab63c0211cceaf0471122e2458af888bb014c22e448b8a4e18ec245464d8c6a1142322cafb13a21f3c23f4643814a22043ea862a8c830f7c1f081588c7f169430440b7816e2b8a31ecae5021a2c8408745078a0e142231cc0b30306155a319c63307f22bd202bc05715d118de572810d16460bba2dfce9702e716fc755817285d32b9402a82e88c673a341d68e8e8c632bdc4a7844e8c5f2bdc44c89450825110654584408ab70b44742855b047118ae1ba86298f4a1232313caf307aa2bc2312ce3d16b238fa311caf71132113a23ecb0708fa0774143462195d2065c2fb46198be217bc18846178cea25fc4fe461395ce070458f81be86df0dbc575411995ca159c30d81188c23182c22741eb947607aa2d8c5b115c5183e5768d5b07f635946bd421595c631cc10a455389ae0b442a9460d924e2bc20ccc1990919182e449889702b9182644b85c308490f5e57b85eb0c0d099e6c083d71ab6359212fc267165e097a303caf7112a2524209460595ee064c44a8412870b05641b5845c85671abc15943079e3a3c7c1c283068b6f35c42db8d728c032b9c13881ba86332bc418c8b4d062d165e14185968bff2bc4229835a8297052c57345fd816202cc0ac45fb87760d0a2fcc2d11e0117de24081a88beb1d8451184408be70b140b245ed969a0e5a2f3c5f10bde05722f1caf5059217722f0c107165a04222efc08d11bd0b364a288de83db0b340f68af08bbb2bd41cd8b2707290f4e3ba83d285c3015417045db87761192025c04b021502160428ae28bb32b9c22d85d28baf1adc5408a748bab1adc57545d3807e06e21adcaf105f20d6a2e8c7d50919173e53f8a748b9b25dc29645cb95d2073c59081d081c32bc41dc853e80772b8c01d83b901c105564a281548b930eec49383928b8f25ac2cbcaa714e915ce573814b037912a63b181ba88130af40ac414b829612a457c40b7816e102457242e39c4e2bcc7238e4907aa384c25d41fd8b2e07f457640dd955210ca02dc0db00b60372142ca7f050a0b2c57c4219837201bc0dd411995ca08645b88420822f045c08c8b0680b32bf427482e280af016402b8af285672bf455482b2877f0efc19d4215834a08542c48c828ae3253c2a6c5eb089d0ff61dd819308cd0f1e0b88166838b15c46868ae915ce33e42a781c51a2a34a211ac3fd0a9907361e38573039a15642b882348a0f0f1c28342218ae215cc1e381cd0ab208847894173878e05ca26ec57109b90eae2ac83aa844f156411344ab8ae207342558d92845f156411744f78ab213da2e0c571038903de0e6857101ed06d62b881b4836715c42ac81cd036512ce2b881cd09650ec62b881cd076108260e685710ab2082472c43a3839a15c41d144ad8ae20734256422d8ae20734116421f8ae2073410f42158ae2073410a41a58ae207340d2438b8ae207341c58d6689b30ff426c42bb87fa0aea26dc3fd09b50e3e1fe838e89af0ff426b450b8ae6142a284c5730a1108e61e3823884770f1c75a823a8b7f15cc77642d18ae63bba0f6c1ed05a22bd20cac191032a05622dcc3d71a8a353a2dbc7330e5e059a2d9cafb02ce149c3e682d88b63038458d80de810b021457545af95fa1b0c55584328b5b065c2d5c28b04cd0d460e685711a1a08b21a7c34f06a22c1a2d4c9451241169e7148af31c9639342d1c3551c62384470d459f9c8e39241aa8e11097516761fe8f170afe147c26d84d70b2b0adc20682df0b29166e2488b8707a516660d589fc8b2f1ac457545938e2a16e424c44df8902121c103ca13140d002e2b884df040e342c2ba85930015081e103800a8aeb153c67b45739dc614dc7724571997a15c465e8cbf02962b9a2b8caf9095232fa1fec3fd15f507360e68ae28ab315c457a85590aea2bc21e3cae3078e15cc57845959f0e084a2c9c1c50369))) (q (q (ReplayFast.packedGroup 6 0x160e5558582847f2bd41dc823e8c5b005c009865489ef004c00a865a856702ac1594199814a02a40cc422f92fe1acc3164209841208ba0d7c1af045d0ade10484f684570adc115421b856e086a367c6cf1ce106d60da86d4842f365c10b46d39a561b4a24ec49d15f907de05281f68d5b14dc35646cd8dce2bda0c6c1fb031911ce23986cc8d1f1a3c57e448b818a122a315c0a50c550f9e29b83e68b23222c2c8452187c2148233ec96f0cf900be059802e88ef11dc57d414f8296053a3a6c039082f04540ed804900d5105620a841704b5115e22b8af88b53249c2d443d383562802025cae5022a012a1a3c64b05a5048e64d8c99068e048a169caed0b8a0f4a15ac2d305691d0612d81c68e7b2bec32586928e73060c0bf81588c87190c0d547098e123c7239bc6a90eb11cd66bd84b48e531ca433d44ab9cf23a02106c4ab04191276274824909391aae576864b0d561262399c94505311b1657987d70d891cc6576859b0846192c069815c8e5f0dc421446e592921b9237bcf0915f62be4779833d0ded15462868550861b0c34257472d924e119a1dac3b5060d1cae4b48af88daf06fc58d81bc838b071436945598ab21b4a352ce490dad0626573827103121a92394c3891af506ce5748d0d0a9e06ca393caf908162cd4202470b95ee248c4a084668dd70a4413545b3862227f220ec52b0ad2059a20dc17101a10e261fd8d5c85e73c7478f82f3083a106c1c44347800a18520e0c5390382052c1a3459d95f627443e684828a4305fc29040cd852a041a060c0cd018203242d945798836102a28fcf150b3a147c77e8ef5067a15e206dc02b01b51ba60ec86ea83e7015c0f9467d8d561ba222bc45716be100232bce3d1c7e19f432b462599f22b9c5748d0d0a9e1c2a171c6d70c4a0b8a392ce310e251c8e28e85388e432bdc49384648e3f365410b471b9a521b4a38cca01175627f22c8c5a50b211c4e72386d68e1b00fc300470b846e0c32356c07907cd164635685908e131bcc78f47078c92274c31d871308bd1c161868d508e070c3425846ff9c623a0472386d71cd9167e2cf86d685b70b6c53a45958bf23d742ca46fd9d0216fa37ccd910419165678a85799e4e135c2ca409d813a2c1a103c969040d12b62bc86d6875712b41d546f78a1a17e42a8c55104691bce20d841d02c91bbe4b48a3b040d1bb62f381e88dd709e40dd46e98c9619320cdc04f0166066a2b1c56315f118b631686470d0914860ff85208ac72a442a242f585ea158a017c035005d1b9e4a2833a8dcb249c49046e386aa3842370c97b154e175a25ec4bb09791b7e3d085d08dbb02d405b863115c91b6e35586ad02b917862f08ae4848335c41208d728db30a3c12f469997021a622bcce2915e62bc470983550af11a4e3498afa8d3f284c504459f9c522bcc70e8e310b3d10d64ac84348d3b3bf434e46998182032434c44eb9e4e3c4427585948d3b3c44275469995f6149c24183010f9a19240b34693956607aa330ca8115d511e657d847902b9195e4368166881b1f5c4aa85c51566195a16fc40d05bd167634f859c86a31a643498350846b1a7c11a41cd8d321a4c34e86610399088634e86990d26198411044bd8d3a12f2255c6930d3212aa175c69d05d503de34980f689671a4c34c84b287631a4c34c83b087471a4c1d144ad8d261a64256422d8d261a6411641a58d260692186c69906190e2e34c86930715002e34c800b1a86356215bc69f056d0b7e34f82de8daf1a7472e46d58d323502369c6991a7d1b3e34e8e5e8d9b12940dc46c98356282223cc3110c9611e2362caf312aa15b423a46c195f62acc4b485498fae120a24ecafd093a2d1421443338666042a230c7130a9107d60a1846083671a6434e8693036612f435081f48b2b1a7c26d85948d7f10c40dd45d394262bc421885d315cd1af64a784628d771a6434983a3061a15d411642ed8ace0bb235cc4b1096b12d410646a595ce00fc35246b180ae06a2353cb5306251a96573814308d606e2351caf108d60c4a350ce270c4a38a234fcafb1ede2ad47b8469d9ca62bdc44c8e5484cf35ac13342e185c22bca1eec4e915fa0dbc1ee8bb10859090638c824115d91a6e0c38ae88a43050c29046999a6a07f469b45b995da35746b485b889a7134c578418f8bf23c520c5c18f031512de25b83aa847b35c411e8d728d2f2b8c04183b90b610636146818d04e202d428d826a843f1a4c5728c850b12087a34ac8e3174a2382246c15d0c16123210ac2150d27317405b8c5e8cf735446b2867a8d23161c71a468f89d20f6402c8b4509391a3611c85528d172be450984468d131acc35a815c86132bd449383088d0f171447546858cea114223bc2d9172a11da340cae3022a1a02332ce3d070238fa1ffc20d1af63642082c3ff020913ce0a1840280bb0e4c02e839a841b198410643ab8cc20eaa10bc661042d082633084f2835f19840d741b38cc206ca0fac661041104b60a3812d03e910c6218866515e11a0e4bd84e79476281a11fc39b072e0b1411f44e389c6139c32c417989ce05e22aac51b0aa91a06571803901c5158657280550ac119fe57e8895086516b64ba864c83f335fc13383fb03f115562d68b2f0aa919f671e886f1c7d19ee6be8d45096119e657d8479175212221abcaf7124e0cea068ce3d1c7e) (ReplayFast.packedGroup 6 0x193e3a485ef15fa17c4141867e8387075c0a481c2826f2be4160813687eb2bc422d803f07e918b657889270c9d166634d848709dd10465748183052a013c208423395f628ec11944ab8dda2b9a11ace6d1d0e1414283850d095608d2211cae5051e0a2c316842288670294050897b14761662217caa7085e2e2c219428587720a12337c36f09d219ba065c0c701960e4a200c0950136100217fcae304b61e840b2403795e20bfc01b47b395ce05240eb86d68f5b2ad457d479f819203142c4861515c91e060da85c119f11bae57a8ae315e20ee449a433995f20ce451741f195c601040f846e98f022ba2106c20d15d508b643f86ea832b08b43744011802206523a0c22d0f6502a605487408b0722542c1471d82ae1c72277c4ef15d11e4e3d68ae48ecb1e7c574472b92da1e8a34cca3b0f2516a634c8af6828321fc2d4400f801e0502105c20b15c91bb617c87648dc3116c39546df877a1bb2314c8810dbd10de44186e085cf2bf4173849e88572bf421b8ba7085501ee1b9807a88d309ec23442e595da0b9424d4107851e041a028c30500a10ace05282b2833322840cc41e383c63a32217c42f15f9039e33b81ab0cea039c314453b946a14ea364c51d0dad1a7e51d869e879728ec36442db87960b6a03ecae3022601f42d841b7836e2b9a1d7c3af15e11606559858082e305c419347c581d2059a161c2c115f20dbc161863515d50d6e5738af108b600fc1dc835b05f2086407082bd03151f0e0f687268c67146c1ec854289d72be477984ea83c73a3c31981e289d73bf427547c1830a2b9a275cafb1e120cf4275438d95d20a441c644c582261312362caf314761b1218cc45b0631101616084048dcb21fc3724781864a074402687808f7f2bdc2f5894f01851ef651d861913f917b62f68a0081fb1db459d81ca81f70b4c07d80fd0f77058c0d445af94262b9c01f8af082b72bf444a815b175a16ba03dc07f00f51ee64a28aa70fae22542b7452995da157c35485288f6f3a1c28285070a1a136410982df09ae12ae7938f150bf208e42558e9c8f6b23e44808b088f471e8c2e841e195e22bcc0f0834d06391ece37486f88bbf177c17747b19d3205ca01dcae3057a0b142fe816504b600ea2e7c6b70b9d1eb614a80928f53252414d47a78582100a251c05708e90a7e2f885ef0506057414f84a28f4b2b8c0eb851d04b61e8604185b089ef13dc3bfc41f0efd1e7e0eb815f03a11e7657c845509e713cc57c479b94fe22542e3479995da1dd42cd479795d2061424084ee88332ba4240805508311e5613e865d15cd1e4e5798487033e0cfc5a9834088d30ef423445ed975e27fa22ecae301060ecc08e80d8865709c41954195832a11721cacaf50bda0e522bdc4dd15d2343468a857a83f3353c2dc8d6b03f11cb63968af68f23010c02383948e532bcc4a287d708e906fe19c81be8dd3085426e8d150e3635441c5872915d515963748ae6884b1ad4212435786ae2bda1d8c6350ac908361d8820c819b2b9404580cc8daf1b5c573478f85921472392cae5190a16241d1471d8e3a049a29acaf5111614d2361c18115cd180e4a48724820f0234301810681bb2bf436180dc86ef2bf444a83768cff2bf4553867e89df076c026832488d311a4277478d86721154341430194b6297418044419252110239bc5eb0e6d1e2e12d878981321e1e048834085c32b940e382e104b501c6038840286af21fc1ab42e185c2023c19f476d851e1db23c2cae30f06178239bc7750e6d1e0e0c980c284ab09540b342a981d20aa23c0c15f02c907560c2851d03a91dfe02881588d3321fc3bd43f780aa0fda20cc295083119464b686988c1b2bdc17c860d0675187664d861d193103be0778af088ef058c23b462d8b8a2bb2216cafd0d6e2a04216415b95fa1b0c32841418282056c316463f8bde18fa3bdcaf7129217ac209477180da01cc2e5476d82c606a23b5c28f0ad115ee2bd85750e3512462488499171a2bb23b4c2dd13951d9e02b805508451d9622d82928af70fcc2bd86d284171dd41054741850617421a4cae503921d02049cae502260d22040c08101260d020f0c08101260782364ca1312d21b22257cd451a9e12bc57546bd95ee17ac35e442d885a2ec4215410d95ca044c08647639af6085a2d9c1ab0b651cae218846b0e56281a16cc48317020b621a3caed15660d1a3afc1ab0cfa05723aec74b13f914a62948aec8eaf224444781ab0ead1af635e8af6843f2b8c639821e8eaf29944fe47558036006400e830a8ea72bac259875287ab0f54709475387f612da309c1d70c251c363868ae68c9f193c222475181a205bc1af460f9a9e183a392c5c511c908ae5798e2906aa1c92109c22b04251b962f586e4879b015c1e6438984221b52106c4b5071208323a7c21704111b5605a86d48837184471a420188360d7a03dc20100f51bb613d81788a8f23cc2a342e596ea0b92297c52f0a5a0572257c4af0e511bae2f885ef0bce14bc34cc7a50ba108ce57d8aa70a91086e10d823281832bec34c80c08dcf183c37c46159936185464c46d584e2060437546a5834a08da33cce4b0d9d16ae0c085aa86af0d5c57b4333865a0cca1d7ce11075d0d5e4a283568b1f2bec55987d70cf112ee2c78712875f0ebc38986a507aa38a425d465b82da179a32ac6ed15ed)) (q (ReplayFast.packedGroup 6 0x38d427c85a705d61b3c27f8e850a0e3a6c28682390bf21bdc78a8f2f09d61bb424081731c221d9474b8e1b01a21bfa176c2ed0a890b9e2d78431062a2bc203cca1315e2284c4b483b900f20bf417b87e315e5031657c8969018a26d4504403d807a076c0dd423d89ba06d40058d5305a206ac7518af912d20cf46ae8aed1de60d543768f2f0fc638a42ac85b9056e13f417586251c5219ec25882170b0e38d472586cf1d0a08f2107c6890b5905f62178afc80ef01dc05a8ae280ef02dc03b8af515ca2bdc4a480c281f705f430540778a0a2be457d896900ee2b9405a8ae280ef2bdc1738afb041e095c12e80270d0a0e0c05f825904a602dc3ba85c51292124c03b84830f9e19c407a407785a6058c05b848700ee03ec10542e795f6083c12b825d004e1a141c180bf0a0a2be405b89d105ce02d457142e795ca1dd42e2849315ee03d657285c50eea03d2112c0ed08d9083e107825704ba009c342850515f22bdc44a89710b9e2baa095c5c5129204aa107c25704ba009c342850515f2096412980b705ce089457d820f13a21f3c57180b515ee2b944a4820b15f601dc4b48482841f095c12e802715f60b9c1128685017e141457c825904a602dc1f387010df62bdc10780b515c5083e3258ae512920fa410582a9041e01dc44b889303561c621f4caf3129e17143eb86c509e90f9e12b825d004e1a141c180bf016e0f9c05a8ae287cf2b943ba85c50e1e2bdc07ac415129203d43e243838d522baa07fcaed0eea171407f42b98c922bec4e9896908fd02fe05b825704ba14140138ae3016a0ae45798af715ca252405f844e818b2bf4225838306de1cbc57a40bf818a02fc57c8895113221fc2148af506de2bec57589d312d218ec2a2848b08962bc40f684310b5e0ee418ac6a700f10ae657180b515ca2bdc05b82b9112a18c215cc2b9004e141457c825d04ae02dc18a8a3b15f50c5618a81e915e90c561738afb0f5a274c2a442b98a0a2be44b48afa856b0ae415a420f80ae058c31041a9890a083a0a9c1ab0fc5053e0d587ea80f310c42d78314804f009c575407780ae121c0d4406193fa121c0d4402780ee009c3598af700c202dc4a4826280ef2b9405a8ae280c7111c5bf844c80c3174c01387470a6e27f42e98253004e1aa457d8aed15ce096424387650e8e14dc2828af9016e092c030805700c62bda030caf713fe1fac0be843115e212942398061029e054c1f483e70d5a01dc18a83bb0bf5018e2e98afb004e1d1c2f6848704b2094c0d48063016e17ec3f0807906d62b8a3f0c3bb0a0a2be4509843115c60dac2d787e68bf7118c5d284648ba7009c35b8afd07ca0f8c1b58ae2804f2b9c571850515f22bdc05d80b90fc22bec05b8259016a1f943f58af1007e2b944a4824b0fda10c42e98061004e0dac03b87e9062a21fc2fd47ed95c62bdc05d80b90fc202dc29b80b50fca27fa3f5ca130bd91fa657a8ae30172141457c825904962bc41dc803f0fd610c43f485d28fd714dc4ff47e980c2009c1b587e780ee0c523f2caf715ca252433a86770c16113a3f0c3670cff14dc33f8afa8ef33514106467d8cea19f221acaad0ef228e421a47bb8f761932297c52f15f915465848a870a65142624385088a0b1f843f28afd07be0f841b58ae2847b141428387b70aa239b42fc822b0472386c74d84b5047a1cb23dac7b51d1d1f963f28af7112a02dc4a4844e8fcb2b9405a8ae28fc728ec4fe402780f2009c0ac4673829619ca3f0c7e115ca02d457147e18fc22bd412e8257016e0f5c57e84e915ee10a444c8949089d10ae1b784e9085513c608f808301b113b657883b9007e13c2229c45309021122039caf509da0ea41c8406f80de019c3e3406d80e601b43e342af95ee0aba3f0cae3016e02d45728af71292030a3efc64905511f760f783148fb72ba43768ae68fb32be427486f30af20a9c0a481648af32be416485788c03059428e80390c011f4e496855e8343072c0d081a884eb09d413547d18cfe2bea3e6c2f90ae22bca3e5c02105fd1e6605b844e8db31e6436c859a8c5325f431446b98d722bda3e4c5bd11e623aa01ac0bb006a00423e3cae903a22c940e947a98b8a2acc3d447a192fa281a27ac60b11bd128657e84f515fa145c0fd84a0882b2b942e289490eea17ac21342d985b22bea08bc415022d183e0fd8aeb1a8a183a3a4c15d0fa21232297c9710a5d1a5e57181130d2d1d0e57381810e19167657d8a3b0b391cb6193800303c51b464a286b990fe1cb2342c7ad15560b9a327caed1ab60fec35c456995fa084402c452f94fe10aa0fbc1f715f50e760b1868483ef02dc1ce851b03ee07ec26a8ae283ef07dc2f58af683ef2bb41ce874b15ca2bac3278203040a07dc57c867d15c615a40fb8ae315da1d2c1ce851b15ca2bac57c867d0c9e081410187d70da209b457b8af10bde17c429746d18c720e2400085e715ed15a6579877f0002179c57b452f8c1614ba0fbc39d0c9e08141018aed15661d243a1851b15d615a4238845507b20a4c57987d7147607dc1368af70da22bc20fbc39d0a36193c101820508aa0f641498af315da2b9457581f70c322bda0fbc73d15ee17c42f3860b15c618e40fb4293883e0a4a368c281128a11b2327c39d0a362b9436a8ae2873b193c57b41f582b20e740fa449b95da192c33686d10935) (ReplayFast.packedGroup 6 0x2bd4274803715cd029e0128af300122ba400a85e702da107c3198ae681470c8457940378f3a1dfa014c00907b20094579851b15e21f6a012c025112a2bda012cae715ee009400480a307b21f5c00a8aa70bd617bc2f8894502aa179c14f8ae5050600040f68a3b00521adc57540298052165c4cc88b10f3a2bd40ac877f077e00dc23688190541028e0048025002a2a9c5748af7112a25144c2816d0fae0a84051826d083e2bc451d846d103a19d450440a38d8e028c053859707b21f5c28d8121147603cc2a18ae6824f150c57340f3844a03ca090c6c70cea191c4c2845102420c02012caf915d61adc3cd8af680132ba40128af304662b9c0128af3147625ec30b89fd0d0610cc158874503721a6c0128af315ce2a9c51d829b15ca25ec05b828d004a2bcc51d861708660ac414d8ae512f62a9c00484cf097207ac0938295045209cc57b4127804a2bcc3418a3b15da07d457b400992f62a9c0128af3147627f43a2861708660ac453a8ae70f1a1ecc3eb829b15ca02dc0048295024e2b9c3c6897b022a044c0d4866115e9049e0cc805700920a8c0c9810d0352198457a4009804a2bcc4bd8683154e28ec4fe87450c2e10cc1588a75029a1cfc0048ae70f1a1f5c14d80b715da049c0128af312f62a9c51d89fd0e8a185c21982b10cc229d2093caf50442064c14c856f024d088657682b10fae2b94110825b0c7a02341398af6851b2bc4146803f15ea0b2c1dc86a315ee1ee44a28697078e0a62119caf9147625ec553861708660ac42e78aea8373264c2e341a98fb208ca0ccc1c70326177a012c0250e9501c614b83c503510096012897b154e2bdc44a85cf15d500964bd829b004a27f451d848715d2005455380b713fe2bdc2f380010faa06645728ae708622be40dc80710986133c36a407183da2254572805509e61c9c03881590c720a7457888250676064c3c582e8837325ec2ea802986de199c1618af4804b0a6c5728ae900aa25ec00a8aa70d8e19d417b848713fe10c4012843715d5009657a8af7112a19bc575879b08fe2be40b684870cea0154573847315ce00a4012829104e2142433981b888ff2b9c57c816d0c7211ce0ac86410f4e06860a5866d08a22bb40b1829503410bde33a897b13f90a6e2f58af6833b2b9402a80cc802b0a6c5738ae9002a0674006838885372b942f58af6850b2bdc13b827f0675067628d897b098e13240b58aa7016e2bac35b843715ea067403f8af7011a17ac2f8889515ca29d403d8a7914f60a6c1428af085372bb457b853b08e60cec14d892502ba06ac24d82f70d5511ce5768947127e09fc202c76f0a5105fe5738af9028605fc279878f0dad0a363ab85d715d5088657c84e90af20b620e6c221039a3c920facaf30bde17c414181f515f6186439e41f5928a22541b485e68317062c0fa410b880a2be2022cae502ca096c022810a816b2b9405a828d01250a060388164824f0a04093853c815302ac15880a888df2bdc4a4833a847b1aa43ad823c844b089423a42e395da1aa43ba852a845708ac1718712889b2acc3434175939a05d21e6c3a5073e19620e8cae903a60f340e842cf80aa0b3a225ca35141a282219fcae900aa1882187ce2915e60fb427e86e30b0d054e1638164811f121c51d819f064a0cfc574830f011e1472008c36b02b2107c0198010815b2ba40c080ac81f303e457d40a5830a17da050c0a50142054a037cae700de184a0a7caf70e42222c443814e888f02b4574403d807a2b9a217c7d5091905c60b881e2859b1ed474642738fae0b320bcc2730a2211bc0bc442b95ee0ff42d843ed89f213ec3508e3487d335140fc4315842a1564312831486430154240833e846f085411b412790c6218438e8321024d0f9e57a808307420ecc1cc4383868e182a1adcaf90f56274403143319b12183c37c43279a2a1c6a18bc2170c1d018e0318af8862b2bac6a284af0c9e07ea17ecf1d067a0fb457c42f78eee157a176c331062d0b9e0fd85aa85872a9c4418a74857313a457e8aeb0d5e25ec215425d95f611fc5d7848884b335a46bf425395ee17ea125ca1305cd08f63b78758841f0d9c37641b795e202e41b5826d02e70af429f416f8f5a1072091caf70a62118a07cc52705b1032651d8a06818b284c50440bf85722bea056c15f03ae1f1a03cc14b036d01de57285bb084e03e4470402795c62bdc05a8ae5129202dc227850515f63c24639821509ba06d40058ae3016a2b9457b8c831d4602e403b8d5d15da02fc013825d04b2095c12980b70496225444b8893113221fc7ae81ab0852127c73c8af51cca0dbc3d68aeb1a8a354c168820f02c601e43628ae70f8e2ba4686857b03ae16e409186bb0cf612c410b820902e62be457d896902de032405687e30d3e0d6a03cc0b704a6096412e8505004e02fc03b8c7315c602d412b8af7112a39e444c842906de127c3d6887f15ea083c5758893112e06ac57d8af912d2182c0b6863506d60b0c03c80c4841f2bac57b887f1cca224c44b81ab112a3d7457c8afb12d207ac322820f042a13740da8d451aa6320c57286150af616e4579800b05a22bac0d58afb1e123a8c6ae8aed15d2343435d867b0962085c1048ae7015a05ca107c20f0c1505ce1768af11c2608f2056cae91c522bcc57c8afb067a3c2477980ad02de0c9c2db84b50c22)))) (q (q (q (ReplayFast.packedGroup 6 0x2bca02ccae700b22bda126c6e105d907c601384d482572bc401f83b9059613b45a986a280b32b8c0958afb15ea2b8c02c8af102de2b9436a416f95da2acc33e86a912d22b8c01f82e3129203fc2938167000a1f3c0b7843108b611ac06980630c1604bc22640d381a627fa0b7cae715c60ee4361827103761474041865d01b2047c20a40ed889e1214305405995ce2bdc02c8afb0fd6034c4b48a13090a2b8c305877b15ca1b5206bcaed1566170c2af801480b3016406b80ed15ed035e57b87af124e035a076c05906ae2b8c57980ed00b22b9c3e0848109d6249c3d78a9115f621fc26e85470a4e1b945728295014a05bc028831d0ac505be126834b0c76117c36581f1091a05ba0f8c56315f503b60f8835700b1035e07680d7142620fa0f8c05915e61ebc57b892703e203b406b8a13107d07c6576805900ae12043e08afb156611143d78a910a4e05bc29b83d90d1505be57b89270f5e12ac509862d06f2033c077405980b22b9a095c02709a90166571818504d6016457d80c592d228ec0f880c482072bec51d86c080b32b9c57d8aed15662bcc3548af715ea2b8c02c83e307ca040c1b984910efe2b9422982e301fe04ac0b3410395c611bc02c83e507c60f6429b8af715f62bb45598af30d522bd457182d3014a05bc229810309ed05be509816e88df2b9436a444595da1aa42de871505f50dbe57686a90eea04ac20e405995ee2bec26e8ae3088a0164248877a80b32bb435482e3068e2bd402c842906de15142b381f8888b2b9436a44339ab61c0c68683a287db2acc2e183ec82df2bb417186a90eea05ba0fcc1f915ed0de657b887f08dd0d6e3ad876f0e22123a17acaf70bde0efa0f8caf7128a034c33a860b0a9618da0a0c5e7028103be077844503e60bd40f8426b851609c401381fb04d5029602b8163014905be57c853306b605bc1bc43eb847239b411d843285fb3c7417e870907d60172172c55f05c911ce4b484730fd513d644987a288e7034c23944f383f6009c26a44eb80ae077c19242238d6e2bf20f5cd5d0445040657d87d71476120c08081ea819b14840668158863b0f6418e44dd8d6e1e6a269c4cf07f61d8a267c705042d132604d872680bf017c16b44338dfa10ca258cf271c363c54088855a842f35746b284b1042d131e53f8582820f041c00a44c5859613a402e434d869a125657a83b900fe12521a8c41b06a112d670d8110893b2204150439b95ea0b2c274839b00ba0872111c70504450c76290849c82230c7408844b19a8a1c0a11ace65046912be51d8616894b210c231439b95ea0b2c274839a893f25bc326449b92d206ac503898f0ba1125657a82cb09d20e4a205cd89004d0bbe572808902260bba0bdcaf90c82102a03ccaeb152205ec03c849486330c64578443f8a6e1a6c21f89fc86a319e42d1835084473594111422b84560eba24cc5370fa1124644c8af6891b0f6433f404595ca02cc022448b95ce11543d9448994761ca2242c67513fd01ae0c9844e809b076c026806a88ff009c174447382ba182c3ea852c85470f6415143c182ba06ac33642758a2209d20dec03f078209ec07240f392aa1602034c0f315e5019e03480670379114e57289490bd61dd432f40158926005424c435f86be195c578835515e5034606886650c4d044633c83510d4238c2045cae50116015412d80b10221114657b85eb09c10d3601a815882ab2bc41a6815487ff146c1ec844885f7124c3b68490842b08543698d0d046d088e6a28aeb07fe0bec1fd8d5d0e0508761e6851c80f309f403c41d3843a088c0e9443d83da0c4a1bcc36f14fe0de2079c94501e50726574805505220722219c2310a3d0b1e3818575058d108e04688e2867f2ba4148833e87ef0fdc3b34131825e04c421e43f385ee16e21f6c89704e50efe57b8945112e113a1dbcd650ec5036e01680da834b06943698d0d0d4906be16782f705a206a40d741a183422ba21d3c96f0f7503de0e180f686a3393436743218c220fb218ec6111c6d0c062c383ec842f35f410b42fb9afa1be2005c781001506d60da8d5285ef06d46aa42cf836a002a163c35109610b0e1a88d50842b08541f942b3842a13720d2c1a507e50ac60c08600832b06543bc406f80de2ba2151c2f908a508360ca820c854325f42e8429f88aa19aa052c0a515d10a6e1678ae8851b13145714283951a17d212cc6d115ed08ce1488422806b0bec01a40dd81ba2bf20bcc3b702f106e62fd8af683232204328400f8322003a0a6c21509ba06d42ac814d0c4a06e4257874e84532524305892084432b946428589071507e6305877a83eb224c39541cb838a1e040dc82150c4906be38f81ae8387069426e41b99aaa354413341a995da356c1fd825882ab0b1c18e414d80163554168413788d6070a06ec97b01b9049e10a84dd036a002c6a28d5305a20adc2bd81f881fb2b94642858901ed037e64d861f1931029e57183a709a6037a014c3810d4500260048ae2804b067c2438ae903962cec284401595d20a3c0b180fc80132bdc0048af9002a1e6c57540158d6e2baa004c0090bd62bda004c0150012146c0128af307b200a40538ae9024d048609b877e814f029c57b40a98bce1742053c5f1083e02a432d402995ee07b4572800907b2009457980150bde17c41418029014e00043ea85cd0566) (ReplayFast.packedGroup 6 0x321206fcae51292153202ccaf7002e2bec5788ae7007e00c438c85ed146a28e42188059002e2bdc2f68a110e3228e451a89690fc62bcc559867d15ce2bc402a80e1086200fc1dc80df04960b1415e851d04e206ec32e807f0e71038657a887f045a030c3c1823d0522252434c85e107920aac211405995ca10544a485eb0d861cdc138816f04a6030c0dd8129004e016457a81dd02ee038c28b85110249013612d804c81bf1a5c013403b95e200fc57a83b90d2e092403f82ff00760c4c04b8398802f005c57d40a98be2182c054401795e2005c17c848115ee2b9c0c2803f08b6037c02a80e715da19f4070827d0952064457a887f02e60784116851d089e06e44a483bb07a2010c148878481c32bdc26e8afd002e2b9c0738aed01be065c0e08af103360be407082bd030507060c68af4832f2bdc26e8afd002e2bc457380e715da19f406f805508b6061417c84810e6e009c0cb8af103360be407082bd0305065e57a817303c208b43c182910691064613e8af107721e5404182ac831b18fc32141838a360e22073c0df15ee137457e8ae70319037e57b84dd15fa2b944a480df15ee137457e851b15ee137457e8ae7030a09aa06fcaed02de146c00940bf95ee17ac4a486750cee182c227401783062bd4573818515e61f5c57b894509ba2bf40c881c1156607c40cb80bf15e22b9c0cd803f030a2bcc3eb829500f6039c0b081ff03a2005c06f81df0e0e110c1058298817f28ec4b48439091202fc2ce822500ae11140b3420b86c60c620f8caf107722b9c22d803f030a2514572816f082a15b430587cd04e203bc15641c195e2060c57a8ae715ee137457e8aed0382066c0738161032e2bb414a8ae7030a2bcc57b84390d6212220e0c19115e62bdc57285710d8a182a0cbcaf30fae2bdc4a28059147611d20c8c18315ea2bc45738af315ee137457e816d12de06440cd80e70e7a2bb20c8cae70d662b941a38af715e606140c88675087212241458057074d064657b8af300b212220c1caf3030605cc3258a3b0b1d060e5768af715ce137457e818d15e61efc572417395ee08b40f4416f95ca17ac1054159880a2bb209fcaed1ab60fec1db413d832e120418283fe826f2b942c48c850e4a0b1a07ec819103a018a07cc4590dbd039e03d83b904da05cc0ac40df82b20d9c09f813c81b7187457c8c9b19321e7c06f861b0aa1035657b8943124a118a067cae715e211ac0aa87b3007e0134121830b01aa0c6a062c3f107de1b22060c6ef040212ea050c3530e9901967138af30836019204ac4ef090e27f2026c243009a0592014cae715e20ee4014407d8d7e070203cc271007e04da033cd450755019633c83d509690166009803195fa1adc297402d879a08fa009c01315cd005657a865909c6147404183a9072d004e02c81fb15ee004c00a8aed01422bec02c81fd15660b4c12880a48027004c578802b002a2bb457d85eb12d21dd4509867d040e034c29d8a390b8a08a44928528805724b4141401595ee01645768ae30026033c5788afb15ea0284572801500a212040c2867d03ea179c0dc83bb004e0914102820304220e340e4828d06ce092420f82b502c9005657b805915da004c5788afb142619f4050896903fa081c06984df0a7628e45768057156611cc30585ef0029004e576801315f60b8c571803f014225a402c805715ee1b0c138802b08b61bb417c82a30bb206ec03283e30296077c383802d1522064412a402d95ea0ee406d838480572bb40098af70bd62bec33e802b15ea25240b7856704c500ae57b802b15f5004e02c8ae301422b940178013041e0812009c05915da004c75180a115ee2bec33e896903fa015c0168af715f600ac576402d805a284c103853b09be034c51c84f5156611cc30585e7002900b66ad854f18e62b8c15980fd0e362b9457a8d451a9e35940a68aed07f6060c1878e6505d63cbc7148af70b1232141aa833d03fa384c09586910cf21e6c7ae84331de61cd42568f09046900562e1844f08ca005449f87d2805721fc0f8867d12d22acc31f864313fe27f41168a0b147208f41e48285139e1c5c210401380b22bb457180a115ca00bc01f8afb147601e43708af5077203040c2820f0dda12040098031005a00ac03e84a7072a0e4c04a803b0f4a019c2e540c195c62bd41dc89690192092c15e8210814301640fd80a115ed00a601f87b3059600a2050cafb15e609945798afb01ce2bd4050856b02dd028602c825715ca01645718afb15e628ec0738af507722bb433e896903fa015c34b80c1128a1f5c55980c50d26089407c816308c216f423880a1002a0a3c0c2843b03a20fd428e4265818a2bc2050caf3128a25a405087e304c61d2a073caf315da01e657d867d147625a402c81fd15c62bdc3df81f1019e0f6c370803f0bce030c4258941129a01e4073823d05ba0b6203cc5a504ca01e437a86f10e221da20c1c2f707d20c5a077c4f115c5033e5788a130c5a033c3d7892701dd00be0c1802e83e31d84508844080b32bdc1a5837315f62b8c02c819115ce2bb40f84175946a282c0ba41918ace0dbc0c8437395ce2b8c57286d486972b9c571834b15ca1b521b7c5910ebd0d2e02c8afb10fe2b8c1a586c3156609ac1b7434b95da07c202ccaf715c6016457381f080b301645738ae315da114c36a431d8e66)) (q (ReplayFast.packedGroup 6 0x2b9c57a800b15f204ec35e82f5025a188c18880bf0d1e2824221881d09d900c657b8afb15e628ec3eb8031112a2a9c4bd810100d100c657b8afb15ce002c57e8031025a00aa018ccf90b822bdc639821505ee2b942c48c8501ae099c10f812915f639940058ef515f22bb46ad813f07f608240b582eb025a06640328ae7030a2bcc7518f090fae251451d82251c4e153c67c8e6504e21d5468682f302e239e401885010aba387428382391c6214340c7822b1e4e39b408e8e81042616fc34e8114825b2bcc3eb8945147611b400b812d026904ee57d86c515ee2bcc57686a90b8a2acc1c18272825b2bcc17a8a3b0c2e1f5c4a2846d0cee06ac30583110f420a8419d843106d2054409641358f7a17b409d84a502a204d440e86eb06fa0ce202fc05f15e906c6573800b15f209c4361875480bf020c02f85b0834f007c3e541a395f21ce40d381a30f4d06b60068af504920d32079c7d701e5067e77a81390982141c3d8817282df055c2bf84d7022a05bc109419d8d56182a0cdce6d032d06666ad8d6515da0fec5728589190a1cd46a282c6832f04e47408507029e143411c859482e73bf40b9419195ea020c1d682d6831b049411c818d043505de092855d02ee084a0c6c5530229060e2af849682ef1a3408a41739dea055c2bf84d7022a086c0b7c2bb1e1214620b5ce2715e613f41ea830082b708c478b41598bf2144a0abc5f91e2d053e7438e9c82733a142814133859e1392094c2cf05a104967ae84d8823b3d7426d41159eba0b7a086c44f02661192062c47d15d102563cb80948127024c062410382ae056207cc42f02b903de18883c080770c9401d40ed85622b9a03cc18100f1039e2628af481cb1abc26340e18eee142a06fc3d90931036e06b838a806b143c07c400d801a00d206cc35100c9035e10a82c2818b0434177819309450126572811500920662060c2c90189028e26485e2811f03dc38d4073942625a464d8c990f3e036c30d8a8d0a89016651d824c802b005457a402d807e11ac3d9856500e5005600a84e30059005e2448af280272bb435482e48017005c57b800b15ca1dec449889700b2002c5738ae507ae2bf4009802a80b306ac3f58afa8057146c279400b802634340058ae70a9e005c7518af70b120a540478013052a2b9c00b8af7030a028c573818500260a5400b8af715f6137457e807b01821e5c223805108320a6c20f877f06ce092415a816504b6020c0158af703ea0bd41e5402b80ea2bdc0dc8481030a249c1dd802b0892145428780590029030657b8afb002e07d457982f50795028e57a887f124e0d5c2d48af300aa111c20c804c811f3cbc5098c730566345438d82f705a2028c02a8afb1e121bbc26e82070fd607d44b48e291eba009433a8677030e166467c81ab0cd205840af81f90c1603b411b816b029e078c64281930e0a39941c58e790bc2099c269808d011208241878425011e0bac2d08195053a13fc1a88e111d0a386c74d80c107d5028e57986ef15f501362408af70372119c05b8193033a107c02640758bd602dc049405987860f9c03a80a2805706c40d680d880272b9c00b8af715da056c02c801300b22b9c00b805501be00ac57d401395ca25242f585c50eea05bc1fb80130a362bec015caf714262bb4354802b040e1fac0fa8969090e28d451c86770cd206ac06b893f01d9037e02c805515da2bdc0ad8ae7002e0614240805115f607d433e80df0bce06e41dd8027071a07240c182ff07c60c0c1b882b481bf2bdc5098aed0d5200ac57a853515221ebc43f86b9099a0c24390893f128e234c46a88d70be218ac17d837503560ec42af8a09027226a2039caf507720b2c18f8243069e020c0394059802e2bcc57b82f515f607d41e5404d83262514170403b839e0a1c0b1828f0b3500c65728589190a35141d5401780b22bb457b80310cea19dc305803b002e013457b89490bd6098a026cae5052a015457d8643045a1ad40f2808d0bc201aa00bc0310cee2bdc33a860b002e25242f5844e802f2bdc00b80310cea19dc573803b15ea2bec26e8f5d12d20cf47848af10772153c3058f2f15ca013433480e10a82092c064404d802e00c45738ae515ee19d433b8afb09ba3d7419e8f090a9e182c797844f128a038201dc0310cee2bdc33a860b15e62514227874a8063343402c8aed15ee005c0188f2f1c262bc40938ea30e322bec784833d09ba17b451d8f5d086216bc5798e2915ce33e40e281cb06aa153c27e80e515ee005c573871914762bcc2f685af0862121c02c8aed00622bc414a819f005e00940b1816102be01342f580b70126090c20b816503c20a7401d822d0d66127a026caf3005e0a542d78af703720eec12580df15ea030c3c189490bc2020402640e595ca320c4a485eb0d4a188c06181b9099e2bd473283bb0d2204ac175867904963bcc3db82c51cda12b40f58315081609c40c0828b04d602b413a85170e860ac400a8083023a0392026c0890099037e03d840880b32b9c2a7801700b22bdc57d818d067a3c2433a86770c161aa42638f5d1e5e037c57d867515ee19dc305810305ea28ec24d40df81be03862c48af115e60d5470981271c5213f467c85c1038a0bdc6868c73046e1c141338ea315ee2bd4732812b05d63514779830d09a61a4433c87b71cda12b4106874b08f6) (ReplayFast.packedGroup 6 0x19438481e30e4e3c24124809b013202447518169005e31cc10f8e1101ae085c15b830105d613fc283850d0082002409282131a1a04540ca803a808322640dc862f0bb601ac1c885e1068202140468487084a185c2d9831101f220943d0403780162bd457d8031000a2bdc5738af90a3a00d42908ae5052a015401b8ae7030100de01b816504b61d341928ae506660ca419180b30bfa0924292403b8962135a013c4e915ca0a54041879300ea009a01bc44715cd00d657e86b706ed00860dc892d124a22544bd8413128e0b6a00dcaf715ce2bd40058af900623cbc67c85c1190a069417b8129000a39e4572829500aa162457d854f1cca3bd435482b906ee148403d801b003a008c01082c900ca1c240f187271e120dc4124840f0de6026c04c80911d461ce42fe8169005e00cc639821f1c22035c13382b7006a002468680db09a60c0417584ff0a0e14340928213022a135c793818f0472157425a831504e2128413a811701c500d644c862f0bb601ac1c88341010a121c30485b306221f5416c401b800a2b9457a8afb15ee1aa41bb807b00162be415c829515ce00c401b80b700ea186401a801a806f00140058af915ce2bec57b86a906ee148457a82b9006204ac57280370106009c3c94037800a2b9c018801b15ce060201ac1870e72068c14f82c10d020a02013c0b30bfa06e412482c10b91006e28e8ae5052a015437481d3088e17840b2832d0e9900165738af500162be40188afb15ee2bb43548ab3003617ac4a487750b8a03fc24983f7004e061424584810076076c0028aed003600c40138afb15661aa41698163067d001621380f5000a0594041811f15ce2bdc2f5827100162be401a402795ee2bb400d87750bd600c42e283f715f62acc354849301fe25245738af500162be415c82710c4601940138af715ce2bd40058af915da006c57d82b90bd62524311806504e200dc0418113006900de00d8aed0d862bec3548ae700622acc16981630a3a1f1c1484027884e03d401b8083023e009c05381b8806f2bec3e78ae715ee09c436181b10b8a2524559800b15f214740b2803b0a720524243803f008206fc3d0813107a6225c226403583721414053401b80922b9c57b803115ea002c57c845515ca014457d801b15da1aa444a83dd01ba25ec2c680090c6600d401c8a7b14f2181403385db060600dc00c81a7146a02c42fe804702861344153818b13b211da024cafb15ea2bdc00d800b15f22bb4354889515ce00c409580dd12f61634004853b14f629e43028037889e043413f8103011a14142b0401b80622b94573800b15f22bf400d845500a200dc01ccaf915ea13a4573802100ca05fc124403795fa002c57c8ae70062006c57a812b030a2bdc240845515f62bb45598ae500aa111401a848b09d21aa412d80390be217bc05b8619000600640d3803715ce2be40c284550032069c1d98083078a10ac449860b01ee05b40a58121054e1b5c20180870cb20dfc04f80ae806f043c054808706e20dec01b403995ca002c57c8ae700362bd457b81b90776019c00c81a70a09000e57d8aed15661aa45738af702ca147400180390ae603dc44987d50b1601243b58166808f2bd40418ae708aa0614572805500ba0b5c160804707520e843bf81430dae19641e282970bc1019e573818509160c2c138401b80162be457a8afd09d233e42e08c85034a0bdc0d48ae50b12356c57683fb02662b9c57d854f1cca2bdc77a8f2f1d4631cc06b813f1aca0824051801b0bde01a468684b30e6a0c841758101003a008438481e31e1239e427f85070a1a0494109811509ae3c9c0c782390aba04440338e1c82032b945738af500162be40188afb15ee006c57e84e9014617bc03480b704b6040444c811d010610ac23f411d95ea2bf45728ae700162be457d8af7003613a405185ef00d20c2c138410195ca002c57b8afb15f22bd457e84e915ce00c409580a3003617bc034825b1cca33e42e08c85034a0bdc0d4858918e6035c09f8d5b15da0fec09982091aca153c30c8d0d09661cd419082eb016e17c47518f2f00aa1aa477a81010032020c0d38697077a0ecc7088e1b096a02a41e2842b1cf2224c3058f09017d0406572800b15ee2bec57c8af515fa13a457380a3003617bc034830b04e102fe0d580f7095e08bc14f814b1c521d4436b8e3103b21c4c183819a8153186405b8aed1566071c087828f011a1e442cd81ed0c9602a200dc0a319f2170464281a505ee06a46ad8aed07f604cc572858915ce2bd40058af918e6035c09f82091aca087c7518f2f15fa13a42a78e651dea02fc57b8ae715ea002c57c80310256028c67c85c1190a069417b81a91ab62bb41fd813315ca162463980d7027e08246b28ea31e5e2bf42748afb0a9e399477a801b003e1ecc384843108d617b470886750cee0c043058d0d05d6113c25989450e6a38a470d84b51c623c2403485b504021c4c7368e79032d02fe080801d0042019438481e31e1218bc73c8e29061e0bac6a284ff0e06141c39a850d017d04060dc8ae515ce2bd40058af915ee0eec138875505fe141205fc0d902ed01a657c87b3086217b433b831100d1028e573818080d32b9c57c87b30862281c242848701f21dc43e1406595ea2be416480a2806300c42288afb00621b1457b85eb15e61f5c4a28a3b08da))) (q (q (ReplayFast.packedGroup 6 0xfc02a887f128a12bc36687990caa07bc00080cd066e016200ece2909fa0bac27f8507190a070c2a78ae50b12000c639808f05ee3a8c73c84371e5e0fe40058ef51a1a1c9478487050a1a099c0928213022a135c793818f0472157433c869109a633e4110401b95ca002c57b800315ce2bec004800700aa0a5443f8af90c520d5c35c8721032617c42f780b70c3219a42f3804b0d1216cc14f8487004a06840af816501021e2422b400790fe2bcc00b89450fae28ec257831d044a001c0f486cd0caa17c449487a103e6051c2bb81e7067100266398c8503862b9c2a78ae50b12023c17b81a915ee000c57d800900aa004c578814d003638a41aa84fd00162be40958e6305d602843848e131d463c2421b8f2f07f23bd468687250e0a04fc34886790a02141c28681250426045426b8f27031e08e473c855c80272bb4559863f0d5221fc31486b90e4206ac0c9893f128e02dc30c85e70bda27f4225864b142e121c2af81070025006e57d8aed0d522bdc001887f128a1f5c51d84af01c207a438586cd0caa18643de8929093a1e8416c873b116e22e40a2818280132bb45598af7000621fc0058af915e625143eb84af063a1f240038af108d600fc1e38008803332140e181b503523a8c0058ef5029a38a427e82eb00060fe427f85071c262bb41fd8d5b086e2b942c48f2f18e6023c6a7813f1aca1a4433c855d047205640928213022a135c79381571dfa16fc7408e6d095a1cd4686813680131b3432a81ef087a1272003c62902810016256819a80072bdc0058af9000a000c06f83d90445000e5738af700162be400185eb1292001c31181b90776017c282400795ee000c4a485eb00162be457a8afb006a13a4002853715ce001c09586230012006457381808033006c2ee877b0372225c44985c9035601fc14f80950c821ecc0b4805302ca07e434484010516052c1ce806080132bd457b80030bd62bec573800b15f20014003812b0a6e14ec21a8aed0eea171406a81b9125a14a2003c5eb0a6e2b9c57986c5147612bc0648229063a10fc218881d0051000e0058af9000a2bdc57d803507c20f7c57285fd000604b43c98afb15ee002c0018ae5025a044c23f8e6519f2170464281a505ee06a40948ae70a9e001429b8afb15ee2bd40058af9006a2b94001812d025634343528705027e08241ef83e10bfa1a5c708830105d6356c6b282410b1231cc2598735096a386c0038ae70301001e57686a90032069c1dd81b9001217bc2f883b3077a3a8c0898083003e3c247978ef5078a10ac73c8893017e182a001ccf90b8232140d282f70252002c57c800515ee2bec01a83df07c22b942fe85891e1214dc573854f1cca2bd477a800300f6190439c804f0aae343420886a501a21c141338023005e3a8c73c8e1118e60adc06d84d306020bac013801d0e12078c27f85070a1a001c7978009024a084c08a84d71e4e063c11c855d0cf21a443ae8a3b1c51001e00384bf09e5001e57a800b15f2001457b8afb006a0f7c5738ae5000601ec39c801b09d2177432083e10bfa013c2ab85370046009c1d2839f003a1c247848ea31dea399467c85c1190a069417b854f1a1a1a943828267025200bc70882b70b1204ac63980db09a60c041758e790822078c27f85070a1a14ec14a8f2f1a8a083425a855d0472063c79384d70576084c08a86b7004212e4261800700e211a4062402795ca104414a851d008a0cd4374402395ee2bec005812c80072b940028af715f600d45738003099612fc36a400380162be457a8005004e006c7328cf90b8232140d282f703522b942c48ae715ee2bec01a812d18e6035c09f8129041234342a780db15da0fec6ad84b30e6a0c841758ea31e120f842748f2f1dea177401580090006007401180970e12078c73c84ff0a0e14340928213022a135c793818f0472157425a8e11077211ac01f831f092a0a72001caed1ab633e42e08c85034a0bdc0d48ae50b122b9c57a800b15f2001463980d7027e399409482091a1a153c06d83fb09661cd419082eb004e006c015874b15ee17bc2f8802715ce2bd40058af915f6001401a812d02562b9402a8aed15660f7c1f085fd0a6e0a7c4fe87b30006121c222402b80162be457a8af715f600d42748cf9000a14dc573812d025634342a78c8515ca162463980db07f612cc39a853b1d461aa41ef83e10bfa3c247978e651dea06e41dd85c900fe351432083ab005e00cc70e83af022239b413887550a72038c17e81df02360d6c73c8021032d009e573818080370304573400595f62b9c57b8005003600d4015401b95ee006c4a485eb15ce002c57c8623004e06e41dd805f0a09009e0058ae715f22bd457b8afb006a13a400d85eb1292188c032877b112e224c0d585ed0862009c5738180804f1ecc076401b800a2b9c57a800b15f200c457d8af715ca006c22a8051006e2b9414a80550256022403a85e10c0a2bf42908026806f00dc01c8034806f00c4573801b030a002c57c848b000a022c57280510902115414a805515f62bd457b81d5061605940b0827904f61d343bf829306b20d74160803509d2092428a817b013a177200dccf90b8232140d282f7025200140188e7915ca0a5402a858915ce2bd40058af902562bec2a78e6515ee3bd4797801b07e600d42748521004e00dc00e80230592) (ReplayFast.packedGroup 6 0x18c07e80d90b3e13fc2ae88291c7e39b428382391c223a040ac8d450b7e049477e821302b6073408a8f27071d003e57685c51292008a003c00315ce09c40c0832f00162bdc4a48afb000e124431180b706560a3c145802115da02ac2e28ab30061001e0018af515ee2b9c27482710302001c14582e70a420cac28b8511016e0dac0dc82c10776177402e80cb043a14e2003cae7002e2bd4138818115ee2bec0058aed0b8a2acc0138031000e146c240845507fe0c0c303813d0ad1001e0058afb002e000c57a8af715ce06041388aed0b8a2acc01380311cca36241978c83038633e40d282f703521c7c0d7854f1a1a1a9438286e706420bac1fd8d5b0eaa13a44a48e791e5e001c7518607005200ac00785110a2e060424a8189053a00b2007ce11096a386c09c800f002e2bd457b8ae7030204ac0058afb04e22bb42e28ab3004e00c40dc83bb12d21fac103853b1472005c0018af515ee2bb4573818100162bec0138ab30b8a04ac2748271065e25240dc80d500521cc4496877304d200742af81230842064448082d70bc600ba007cef50a0e004c0a481d7001e14e40df80330bda1cc4147826900da02e41b586410215004e77a8cf90d4a399473c81e30aba08e40098efd0b7e3a0473683af096e3514381403195da02dc2c282690c96166a017c0c70e4500ae1308429017602e432040079e5e39940018d8915ce0cbc64181c319f2069417b81a90e3e06bc2a7800b15f6343435287050dce0c84175801715ea2bdc5768027156617141fd8d5b030209c43aa812b1cf207f45a38d450e0612dc70e81110272001c102820315ea00341dc807908d6039c0d6829d0c820ad407640079c220ebc7368e81029e3a8c11c8c730476001c573801715ea04ac57d87eb00162bec00b800315ea2bdc576802715ce04ac1388181065e25a4103853b14722bb455985c50056192c355859b04d202dc0dc80d50fa500ae5768ab30b8a2bd427489490b0a104c0dc80d5112e182c496873102d2157c3b9801d042214c421082c112021772003c02f000e285c506864b0b36198c134802b003900be73c81391dea089c57685c5156603ac797802707f6356c751823918e6001c325897f0b36164c273826906be38a405b84bd0c0e067a015c0b701a9001e7518c83129239e42c284130c0e182c0cf8007036616fc64c811902e100a64a488970825001670984b50009009e44987a88013000c7518afb002e04ac57c833d1de62bc41dc827105ce2bb4559800b0b8a060473c81fd0406093c07581b71e5e0022000cafb15f225a41dc8003002e003413882e715da2acc00585c503020cbc57b894906c209a41a281fd0b36000415e864b017a092c011c0e90045009607489bd136a1a5403b82a500c5008e57c8aed15661714295841d0a4e1f3c031812f0d2900260378f090011008657685c512921ea42c2801f95da2acc3ef859a803b1dcc3be8b08803717a4227401995e202dc05c836b06860a7415f87dc801314343968008802f002c5798955000600645788afb0d8a0a6457b8ae700360a2c0fd832b016e005c1578311103a1554273401b95da17140798ab3070e067200cc00b15e6000c00c8afb081a2bb41458af710fe1b741958ae68033002c579895500062bd41dc801b15da0a2c0fd855515ce0604138803f02f20cac12f80b70a2e188c1df801915f22bec3628a3b05320c44131820709ce05b4218836b0e860af400a83650625006e5798af700162bec36287d7147603cc55983ed112611e200ccae7073614e200bcaf70bca0efa005c00315ca0cbc57340098aba0632003cef502e5000e004801900162be40038003002e2bcc573845515ee00244a4887f0c1a12043e083fe80332bf4228401780121efc00140139dea05ba004cae5000e000c57b800b15f22bec01a8009052a004c5728009052a2bec57b8007000621fc0058af9128a1f5c51d82590d9a1e640498af103de194c5738185007e1ecc2ff831d07021d340a986a280272bcc3e0805509162b9c22a852100a2004c5728055052a21fc493804c80272bc417c803f019e0554089808900ea022c0848523079e091a004c00700162be457b8afb006a0f64572800310fe2bb43548ae7030a11543d9800915e6120402a801300122bcc003800b15f22bdc57d803507b212ac28d401395e218a435c87210bce19a40c980b70c3219b40a5801304b60ba2009c081080e1e1c22b40098006001c57381e903ed001e0018af7000e17ac4a480c2800f001c00480b500162be4282800b15f22bdc0018ae515ce002402a8afb00262bc400381131a8a005c0958e6306aa153c00d800315ee21fc0058af915ca2b9c004805515f6004c57880071a8a005c0958e63007e0d542a783c507860ff473c805b003209e413d8306803718f40e38e7900860a5c1448019037a0ed42d8401795ca044c43f82590d9a2bc40f7846b007e16c4021863d066e0bb2004cae5000e044c57b800310fe2bcc4a2879915ce09643668af103de0db42d88085008600241788057002e2bea004caf303d217c417a887f0d9a251457686a915f61f5c51d84af0c32089432a87490afa22dc082400795ee000c43f8007085a2bea003c00b15f22b945738af700062bec004800700362bc405087090256398c1aa814d1c263a8c73c83f91dea00745728af1005e)) (q (ReplayFast.packedGroup 5 0x2bdc4a4887f15ce0cac05b844e800b0014578800115f6005c005800315da17145598ae7065e0604138803f15ee252443f80270b22180c00d803111e20c4436d815d003e0d0c075816d0ee61df413488ab04ee22a4137807d01e2077c0ba8af908d60062002c00100162bdc4a486b88003002c0018af712922b9c000800505160cac05b8622800b00040058af71292124457d8ae704e2060457685c51566009c01884128003001c7798af900062b9c57d80171cf2002c000800515ea2bc41dc803f1c260a2c19580b704e20b9c288851703f615544b4833d065e320c0e181810a9e36242708cf9038a01bc68686a505ee1c14133871f001210c4125803d0e1a0b1400a845d02c90026732812706020bac1aa8ea31e5e17b450384e70b3238a40f1869109fe19e4283855d047205640928213022a135c7938f09031d00160018ae700020a2c1958017016e3a8c0fd85551e5e2bec0038af912d20cf4779832f1906070c0c0854f0016399473c8d891426137c10386070a76139c2778cf9038a28e468680ad18e601cc71482f703c61d0406b812904ce1c7c104830f01b20bac09c855d0a0e08e40ac81250426045426b8f271e12063a000c00715ce2bd400b800f15e20034002851b0dda000405c8366800b000c005801715f62bd457b8ae7065e0604138800715f22bb42e28ab3004e00c40078af1007e00240088517077205e400284310496086438682c5002a1174076400580063624573854f065e320c0e18afb1a1a0c9c57b8aed000e2be44b48cf90d4a1c143738f2f1d4639940d782f703521c7c709830105d6039419e8ef31cf2139c784800480230ee45768ab30b8a25a44a4800304be1b6414782330c92192c21382a90c1603bc0698431049600f410c85f2801339940018d8915ce0cbc64181c30a9e343419381af05ee06a438f8e1306020bac5788af515ee001c57c8aed01ca3bcc73c8b470662000425a813900123a8c283400f80162bec0018af715ce06041388aed0b8a2acc0138031000e2be44b4832f1292284c009851b003a000c57c8a1300162bec0c0827115da17145598027006225a41978949002e07f41018205001e107c008828f0ee61df41f18123082606e403181ed104e0b5412e84830c9602944f980fa803b097c36c8413051e192444b80250e622822009c00715f2284c0018af71b122b9c1978c830386153c0058afb1a1a0c9c17b81a90e3e06bc0c0827115da17145598027006203941fd8d5b12d20cf477989491cca39e4797853b0fd6081c2738a391c520c3c03982eb1d46104c0dc80d518e6225c49683a30e6200743828cf90ee6273c3738753059a) (ReplayFast.packedGroup 0 0x2bac5718ae900022bec57b8afd112a25ec0be40018016000c00080050516)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800400000050001000000000000040044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800400000050001000000000000040044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800400000050001000000000000040044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 102, 156, 172, 174, 202, 215, 235, 250] 0x400080000800400000050001000000000000040044000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
