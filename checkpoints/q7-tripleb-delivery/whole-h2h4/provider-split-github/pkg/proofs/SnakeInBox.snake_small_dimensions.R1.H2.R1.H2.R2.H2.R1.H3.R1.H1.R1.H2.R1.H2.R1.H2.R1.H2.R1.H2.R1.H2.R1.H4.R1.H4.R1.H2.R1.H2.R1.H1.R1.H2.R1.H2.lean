import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1776e75cc)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1151df)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1021842e821) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16625449883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x10f1cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x19222424809)) (.fork (leaf 0x10f1b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ce394718c3)) (.fork (leaf 0x11018f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5602c)) (.fork (leaf 0x1161b1) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1da1c43684d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x11718d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc54839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x181efc2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1181c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da334658c5)) (.fork (leaf 0x10716d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc54831) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0x10716f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10c15d) (leaf 0xa213c2684b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1528f4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d63346584b)) (.fork (leaf 0xe21b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xee1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x105177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3346288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1548f8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc31853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b42682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845)) (.fork (leaf 0x1722d454839) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1538f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12e25449883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181d1)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1422744c821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43282d) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda19416825)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39462865)) (.fork (leaf 0x1aa25449815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c61853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b9)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x10a16f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152874)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c4568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc34867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x116a2b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x154878)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10218428821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227448821) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1131ed)) (.fork (leaf 0x1171a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1141b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x11518f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x153876)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10aa13) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3946686d)) (.fork (leaf 0x10e1a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1181f5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19631c61883)) (.fork (leaf 0xde19c31827) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x123896))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a1) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639471863)) (.fork (leaf 0x16224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b)) (.fork (leaf 0x1101b9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd219422825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea35462895)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x112a23)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1568fc)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1816fb2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x16625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a29451825) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2d459895) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1101e9)) (.fork (leaf 0x13a2544681d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17def42a6)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842e851) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844e891) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1b432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xda1942682d) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0xe21b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x10d1b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1101df)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bb)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2cc52835) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeba2d3cb23162614d22d2cb351725168e5308a388b43244448a839c8b3b2e2c1158bd5044d166e5c8894b0632253a1c1c38507060e6a2ccc35506b60eba2cad0352089113e2278e728b27113c7384581889e39ba2bfc44f1cd90fde1fb8d888af70fdc6c3457787ee36122b9c3f71b0515c61fb8d80882310446bd456f882235e22b6c4111aed15ae2088d748a3b10446b944138826357228dc4131ab514562098d588a1b104c6ab450988263552283c00b1a9910e621c8d028a0b10e46804503887233fa280c43919f9103e2078ce2882b105466944ff882a3342215c42b1989101e2158cc287f332d41fc8407194d13ce1fc8ca289e32e0444944d99702224226bcb810d91132e5c086c489932e1432644c3970218ea260cb850bd912d65c085e489572e042f1409b96fe026a168c2d1111e2e5224fc913172512761ed83c889331b6c3b2448d972a22145308a3a88df221453088b888a73a14743845191462e4a227ce67000239a2226c7dd0fbe1f843f183b111fe240c5d0444b932e0fa41e64449971e01541a7803d01cd110e5c5829f0dca1f4221fca0d141e0e7221ecb61154110ee5c6832d005e0cd221accdb19ba026631b80991721104e6a883b91aa510466b786e71ae110366af8bcf1ac1100e6c58d8d02cd0fde6be83bf1afd0fd669f8d3d1a322f2468d400b801634bc69d400b887610f421c8d05086e33dc21a8ce7082a336420983f70806103420883f50016410c8208c688017002c63b43f587ea3212208c411191d10362068c9c8807100c65643f787ee32f2209c413199510f66838d16887710e421b840f1a5634b468c8d1b1a0e344c6818cf519c6336c5e18cdc87f30fe464883b319250fe61fc8c94887333e41de8cfa886f103c21a8ce4881f10dc21c840f080e0fe465b8cb9196232946538ca1192a05d464944398856331a21bc41519a910d621a842b0826332221ac41519ad10ae65f80031981105666683b5199d104e1fb840f19750fde20183f71955100e206840319351036208840d191910462088413208240fc6334413801631d2208c3f51905103e1fb840719510fde20183f71931100e206840319151036206840f207e40f4632440f801631ca206c3f51901101e1fb83f9192d0fde20183f71911100e2018407207a40ec6314407801631c2201c3f518fd0fe61fb8c8707f2100c81c903718bd100e0058c6c87f30fd463d43f787ee0fe481d903918c10fe60058c6e87ef31f41facb8318f1002e5bf8c6a8013002460b800a87e7002460a800a87d70024609800a878b0024608800a87870024603800a800f00245f7800a800b00145d88006877f00145d78006877b00145d68006800700145d58006800300045d48002877300045d38002876b00045d28002876700045d1800287632e145c08b9c875f2e0c5bf8b9a873b2e045c28b9887372dfc5c18b9687332dc40054397969a002a1cacb4900150e4e574800a871f2b9c005438d95ca002a1bac9e900150dce4f2800a865322dc0034327916a001a192c8b3000d0c864588006863322bc0034315915a001a182c8ab000d0bce454800685e3229c00342ef914a001a176c87300050bae438800285d321b400142e790d6000a172c86700050b8e430800a85c3217c00542df90ba002a16ec6fb000d0b0637c800685771bdc00342b98dea001a15bc6f3000d0ad6378800685671bbc00342b18dda001a157c6eb000d0ab6374800685571aa400142a98d4e000a153c6a500050a8e34f800285131a7400142858cca001a13cc663000d09c6330800684c3197c00342558cba001a128c65b000d092e32c8006848b195c00342418caa001a11ec653000d08ee30e80028473186400142378c2e000a105c6150005081e3088002840b182400341f78c0e001a0fac605000d07ce301800683d7180400341e98bfe001a0dcc5fd000d06de2fd8006835b17e400341a98bee001a0cec5c7000506562e180028307170400141818b7a000a0bac5bb000505ce00385b9000905b600385b70009054e00385b50009054600385b30009053e00385b10009053600385af0009052e00185ad0001052600185ab0001051e00185a90001051600185a7000104fe00185a5000104d600185a3000104ce00485a1001504ae2ce80088223166c004410f8b320022086c5730011042e2b88008820715bc00440fd8ada002207cc56b0011030e2848008817f141400440bd8a02002205dc4ff001102e62098008816f104400440b585e60012059c2f1000902c61778004815f0bb400240ad85d60012055c2e9000902a61718004814f0b84002407f8562002203ec2af001101ee156800880f3054c002407782a2001203ac14f000901ce0a6800480e3052c002406f828e0012036c10b000101ae05f800480d302f4002406781760012032c0b90009018e05b800480a702d4002405181620012027c0af000901360568004809701ec000404980f20002022c075000900f60398004806301c4002402f80de0012016c06d000900ae03580048053019c002402780c60012012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e82446cadb10f72aa46268aa08fff1ffc65945038a0634da3e5c7cb201121e63e59006886b10d466f47c38f8633b2439cad515510dbe118822f171a0ebc164836f066921c617c8b8e90df2e4444489cf129521b64778b8c90d707fc5e8820290d313a426e8b9e90cf2e441f183e9171a22244a948659fca2b747f34863824a01e410048619db60d7476e47bd876a0dfc3de47e59c221f94709485f9e5e25fc798485d971a0cb4055832e90b71dfc0e083b1000a0eba428ce4d053e392a425ce1f1c4238447098e0517d637f23e7c7cf17150cc61988b8c89cf139c5c74849971a0cd45da8330908716e429c483f8b16098a41ccb0d16122e8241ac3cd17f60f1a3a9cb8f05f210043a94831972a0b342aa8456904f25ec4bb8ba09037244c48b85bc8e230f541fd83d082bb13940ae84ac8e171c2c388839c8bcf2dac2f3481384e60962407c1e703ca0e6a405c6e50eb9200e0b282588b932e340f481f711d50ede1db897f17210d361a68b8e8a0f1c7c390839c886f2e5420f84b708ad104e1d985c888231c6c38a839c881f247448c839c881b2adc4fd875487ef3b6c1b68edc8017103440183f7082210546b684130016341c2078d0f0a0e0fd4691400b8a0e0fd421b8d271a72002c6a748038806365a206cdab1b52200c2068d9a900710546b4856f0af6146e2018d94882b146c40185031a72105421b8d289007352c2818d2f1a6d140e20a8d251a0e10ae1fc8d0a882b0fe42078d1087f3140c401880b082a10ac3ff83f8901710d467048038f8633ba3ffccaf00c232c23fbce59000e396a3face93000a3a523eccb8f1d420c3c75144059ece10147b447cd8fb21f345ca8fdd15963f6a3eccb8d1fb613547ee47cd9fb613447ee47cba00a152c8014505a04a0fcc8134439a05a00248174437881e345421c87c3086e33ca207c5050f9610d420747cb8f8633c221accdb086a2e1c04a8cdc8447088c5c547c597161b9442987d68f8733a40528cea8f7f34f469f86930d1a0ec22f1cb8b0dca214c2f147bd811602023dbc5cf0cf91ed65c688c1137e17444764785877a0eba3c1c9cb138a2e82364cb8707ca0f6c36485be8f032ae4553477b956e2a9a3b6c5c307390abe3b082af040a0ec23adcb951476311c51e475992922e42157c75d055e1d82115c22b17151d5e1da8757010602023abc04d00a207f23aacaa318762aaa3a9cb8f0b320ebc02a85e08e9f27dc4fc839c8e9b016c1a3437188020f2a1b7cb8d045a08bc11983af06de0dc45cf474b971a0cd421d8b9508be115c0598073075d12c625884bb173d1d261f183e50d071a0c5c34747978a08023a2c22f0242080a1b8cb8d09620dc419a4743839202023a0cb950972108422b4483890612141d74431886610c41cd473f896612f45cf473d91fa241c1d8473b9722253c62389508e73252c5c84735946e2e522fccb9312e617e44b4472b8446089c037872984620eba393c68f0d222e82391ca6314be297453083b10d121a2c5d0470d9f7629947de470797220ec431286fb8b66254237cca0715411bde3bd8ba08deb07f45df820089a313445608b8c8bff048c2ff46f3972a1214091845c80c301845c746958d2a1a5c5d046f18c5219f2377c989130a0ec2376c8bd141a2a8a375ca6714d62e82303cb870d66181c11e82410cf51ba64b68b928da32814501839c8d9318c45c846c7917a23b21a5c34b171d1b166e28dda8d87384411a8e128d831a6c5c846bb92a62e4235bc20705460e7235ac41f0bd91ace5c3827104aa19ea356c54d04011aa635a86aa8d4f1b8452746a59fde0f147f845f9849617e2351cfbb1f7a29c453983b08c0b20dc30246a18762220c4a9469f88322e5234ecbc701cd1a6e1e58c01078d1a663828aa68d0b3bfc78a46819eea0f0c7bb465da01e1972333c5471729199614d80e68cc71f645c54661883e14ba32fc92512620f1a30dc61b2031197630d90168cb7297c52e8ba08cb32ccc5968ba08c6f106431b46578a6e2f942964655971a0c8419388ea8ca7096c5f182568c9b2e3417782f111d50b4e169888d1729192e3878b631551184e3098b8a8c8715240e585328c771e4c35546398a9214ca31bc55f0bd9184659f8610828713ec0a1462f8e02213c3b687648c472a9c62e8aa48c3b3eec2438fbc8c37404c1f590148c331b945274617980a0f3a30ac7a90f4e0e72309cb370c231b943e74609925e1822307c7a50f460e72306c70f155117f64df85fc8c171c14556460992560e72303cb8b0fb2310c3e846059096180e0e982588c0309e41d845ff88b62fd422e45ed839617b22fec9cd13ae2e441be83c88bf709e42fcc329076117de4448b0f146d16d62da8b908bdb151c29a45e5926a1e94335861e8bc72e2c3d08b370f9d17865c7834f17ee0d2a1a7c34f171d15d61f585748bbb10045c740a5814a2e2c3258b9285ef0bf417b839a812f025c31c8b908bb32e5422b845f00e6120c1d745c797162ce43e745c584da074c12e45c38dc21d720e1c971189225ba0d9c1b303861d7a2e0ca0914160e722dfc681170d16f62af852c8b7727644ed8ba08ac315845a28b8a8b6725e42d945b9870e0e241cd45b7965e227c5358a508b6b166c4a785b392fa0ec22d8c685170d16be5c5855f0146088a2d6c6e114161aaa2d5c76718621d822d4c0ef01e2) (ReplayFast.packedGroup 6 0x564131499b84fe046c0c443f187e2273c5c8488b98362e1c021888b136e03540498b90932f27f44ff839c9117222c4de83ef1721222e4e08b8c85db0b9c1758a4e85d30bb41748a4e85a30b444458b8c91fb2e444db873886bb23f41ae8b8c93233b8477b456b9d6a3b2a27fc4ff0ad5263e70b8e2a931b385c718498b8f86380243ccdeb1c01216e6f58e068ae315c46ed48599b3e36da201c4031b611fd66cf8db08fb31f343fa8e188f9b1f0c3ec8e028f871f0c3e68dec8f8715c43e18ddc8ae314742b88dc68a3b100c28e8db2880714242018da08067003c00683b300b60bdc01947fb881227723e5c779037a216a31dc71313e60ee437086b90c751b4e42c86d28beb21642fa45e990b217a22f9c9e30be51b3e57186ce8e8f2b8c5694641968e1902365cb6d14ed19465b689de8c7b2db43fd45f196da19422cacb6d0be1159e5b58b2689f72dac365440b96d618f204ec40b013913e627d84f886f313ec1bc45658ace15921fcc3f910f110d61fc8d33086a1d1c6a2450987f214242ca8d348d4b1a943e548518d4a2142340c68110a1261e7dc8fca930b3edc7e549839f723f224c0cfb71f9125fe7c88fa692eb3e447d249739ea615fa4b8cf2d1e8125be7958f4092db3cb479f496b9e563cfa4b4ceff1e2d254e7808f1492a33b5c776494f9db23bba4a6c4531d81113e71b844e929738e422749499c1e388a4a3ce0d1c4525167078e249277378c6fb49359bca37e2005c00b1ba523160058dd090f334cc28443f990f20fe468648799a12348221cd01d087115ee80d84388adf4074810451ba036408220ac4151b7513ce20a8db8801710540058dbc885713cc6d1441590f2146c2bd856f085610546b5487989e6369a433c4f31b4910e680f84388c37404430d47cba0021f2a428cfff0f951ffe7fe88788fef3fec43c46a59fb21a92340cfd70d49164e7e985928b033f3c2c0457f9eca15fa2bbcf630aed10167b08681080a3dba340c6811ef9114e74184528ae73a042b9456d9cfe15b22b5ce7b0ad5113e724844e8a1b391c28645019c8a140227fce4109fd1fd66ff87d99bd21f366ec87c39b8615c66d7851d88063672284cd430869100e3a384030ae214746b18d410a11100e2018d8e8e8f34c42cacd091a39101e65084068a0b327c20344398b2a10e4282902a887310e481945958b2a1d1c28290288e8f10e481846a58d4a3fb43e68fe28d4b1a947fb45938b263fac3e68fe08b271a947fa45818b023fa43e68fde8b031a947f9457f8afe10147b9457f8d023e022bbc577080a3dc22bbc6811efd114e2bb857f08a63a422bfc7f51d3d15de3ec8eac8ae715cc2bb84531d1d15de3fa8e9c8ae71f64755456d8ada15cc2298e8c8ae71fd474d456d8fb23aa22b5c56b0ada114c745456d8fea3a622b5c7d91d4d113e227856b10a2395a2b5c7f71cc914362c9850d10a23952286c7f71cc514062c0850110a2394a280c7f71cc113fe2bf84ff10a2394227fc7f71cbd13ce27985770856359c2b644f38806364a21ac4350ae615ac2868d64886b100c6c844078a021f0c21a84ff080e13cc3ff47459eb20f947ab440988122e3a37bc97b12ee1bdc2d945dd917e23142ee83c68e571cac5c54743876a028c3a1472384d6049c10046f182ca204a312c3df10cd187e1da86250c3d18b61da862d0c3d02061da808701011b2655484ed171d1aa61f186c88cff0ed405180808bff08bc09087470e8917961dc86a88b5b2e5424285fe8b3f297452f87270e45044e1dc816b0276044a2c1cb870cd21bc2285c3b50bc9110e14b844288df00142374489877216b21b0c4dd078a12241b0850a8013138c00483ff0b06167a2cbcb870cfe30842d844bb84b22f6412e43f387c20fcc25d857d0b2d14c629a8c050a611a7634e80ea81830ef406047d78fae2e2a3e9c7d317151f563ea8b8a8fa31f445c543a5874a2e4243ac00110e924ae1e28aea925328e45ca43eb87d62d3a45cc005117124861f9859681b303645c3467d8cfa2e1a33dc67b170d23d633f8b8691e725445c848f192d62e4a477c973172523b64a68b908993029426441418dce2e0c0a042bd80020af2475c94f17210f0e1e189ea91bf23d45c648dd91e62e3222bc457172923661dc811287470e8c5c843a7874e2e421d4c3a917210eb61d68b9087570eac5c846fd877e1bf2469c3b50101037606e8b8681ab03545c340d781ae2e1a06dc0db170d0cb61968b8c91a30ecc019432b86562e3217ac00505e9117e22f8b9488ab11545ca445b88b62e5222cc4591729117622e8b9482ab0efc0aa48cf878a142a355c3b90d5508961128b8a844f089c5c5422984522e2a1a4c349171d0cd619a8b8c86670ccc5c6432f865e2e32466ca3b1729232e51e8b94916f23ac5c648b5947e2e52459c8ed171922c61f98b6e915f23c45c6435186a22e3a456c347171d22ae4b78b92915325a45c948a780122dd2452ca351729070e0e18b928a2b0ed430f4503972a2b242a58734885714542818d4707ea35246978d331a3e341c21545039a5e140a451c1c50ddf0a5c13143119e5e1bbc798430986120c441cd4895970e20cc31a85be91270fa44db83ca81372e1c04c809a8ee736fc3b98dc0912312dc2688adb0c9517de2fb8b948847108c1cd4585801216142cf44998ed61262447c98b131e))) (q (q (ReplayFast.packedGroup 6 0x2e964308ecf1d5e3ae25cecee51dce2184757856a9677186c3fb865d17392b562a381d30de92b4e3e88c3f0f9d0e361c6838f14ad12ee136858b0975231655b8aaa89e715541be81cb0cc1002e28288c5001636b41f8400b89e6002a2f4cf83140e3e12282cd5f02523582203c5e9080e2cec5c385df0a0917a65c68505008e101a240c481172217a456a8b8c8e8b3d647ab8ba30e8a2b4c5c64ba387de2e1a5ced023087128ee51d8b909737058c5be4b9982ca2e5e27084ac97131cf42f04b858ee6366a01ac0350972049c0c44b838db21de43b24b81966e2804582487790ee227443a4b7f9a7e03dc69e4b4f969e295a561cb8b148e1b94561841095172d745454a6b94d62e2a5bec05b16f12dee5b089f516090c6618c82ef11dd2de601a88d096ef241c2f04b75972a2e341d889df110a0c9c46f4b73983e23d25b8cb9105a22dbe31a873896db308435d4b2f956e2cba305cabf0c152dae14d865295972b2c5b54ac1971a2b044364b6b89a22e525adc2c513ad0c56436831511652d662ef88d102c5275e16c82bc93a70c9417886e887df274c4eb83ef1719274e4e98b9096a702d41dd83ae969f0c1452747678ed61b643b3407780ee0eba5a6c363075d2d2e2af853896931dac1d84b479f6a261c5468b459f8a3f1c30e8fa91f5d073e0e78703171d153e0498b0a886b38443f48e1287f3153c49043f587f20fd421a4b3b8a0a010c2034af19dca1bde75c8ece87e336fc0da8dc0878b1bdc1e18ba085630ecc1cd41d18db6295c1608764839f07440e7826d052e09720e8c3c517162e3c158826d039e12ec12e8a21148e2e2c5c98b3908020f1c1f8830b07be2e442a58b0f172a0f9c1ec8a0115b62a9c0e88b2e87e3280456d86130dca293c591864716610ac615881cf07e22b6c5784b338fda0ec2598c89f07612cbe5ca84d115d52bc65108b8b15cf202c372890c958f36fc3bf8dc087e309b425d42b1971e0f8c5c683f107be0f140e7826d05620f8c5c68ac71716292459c8b92958f2b1c5c942b195e22e2c1ef8b9107c62e3457386d905622e2c59c8b9285630ac43eb8547014a1fa41008081023e07745474af195e22e2c59c8b9295e32e4c5c58b910b661aec44183b10c8e2bc43ea4b2d9bce37ba593cb8b0db21d9415d866296472e2c36c87d705761d9258ac24507612c2e09381fa95e7151c29c4ae595e6198a506ca0d15c92c2670887ed1c252bfe06280ea95e7092c11e88ea95e30a1412a88ea95d7049c22e42b18faa0ac43e74ae98d76098439c4ae7972a27d44448ab714992b9643e887483a30a3c14e847e839f2e3c0e781d103ba10041e341dd861a0c1c1cd41db83b607741cd4ae3839e07441cd4add9b7e1de46e04ad59cea0b4c73b4ad39eae0fc47ac44819cea0b4473b447f890211fa563c3df07e21a822fbcb9513ea2adc35f85f69513191c1d84a478dca2b6c405890d836e1d923f1c7dd0fc5025e04b863501a9242e355839c92130a6c07143c5878a074c5c7870307c62e341f883df172214bc51e854717291f8e3f18ba0914b3c4435ecf271e75190679d8f4e855f05440a681b9055d17a673a82cf1ced140e14d817104ad12d602e89b285b70b6c15e43c5971e1c0c1ef8b911726074c2978a470a96151c5ca862512ee25f42d9897907c62e344378095111214b42e2811104da2b4c07c83f107ce0f645638a21156e237c45980430cee037403e8b9f078a0dac484890b121a19042f484c3026a12d435e876b0a06229454482b30ec9291e0e9852f17262e3c38183e3171a0fc41ef854b0d4214bc2a38a4695a7074c13684ba959f02f45cf4acd87be0f22563cac707c61c0c5c74ac783a614bc2a3826d04b22e5456d8b8d156e1c744f68aac958b2acc55e8ba0958719243e74a9d95b6202a54dcfa115233ecc7e24a8f88020f1a1dbc3b7075d2a3634085930c361fdc28d865d0af52a2e56f88a688ff11fc5cf4a878fc20ec2541c30d060e203a381c3cd17fa0f2237fc6ff0e060e72540cdef1c0929ee4368c45115d29de315851494d71f8432387d494bf189c28a4a4d8e6a0ae445a4a4b84ae2f5c12e45cd8b9a104a524cb8b0db21f7c3eb4a4782a614bc2a58a0a947f0b7415987d6947b2e3455b888903e722cc0f988de8d432e442da85b30c661a8251dc5b30762220c4794a0b972a2adc4f68a0a9473074c51bc5490a5d28d625c815c94672e444448b210e7128c626d84ac94472e1c4e685db10832e1c31a88410cf9288638e8812942f0a3412e4a1397220ec42d9863311e527ae41b89ea94230a5c0714a0b972a26e44ef4a0997222c8443742cf85a20b3c5c849ff971a12fc020832c93f70e7438b8412852b077c14a49eb8e0220aa0c5c18b179a06424f4c5d108251c5e38b87130739279e0b0839a8bab2e1c2cf89b90baa165a2e9c5d30825107620e841b073504ee08d813b11b1279608d815711b1278e1978bf3066527865c8862b16422782384c7090bc927865c8888911f9277e5ca88b5119622144eec6bf076127064f889f3073926f643f88749373298453183b0813302645c349b58e1e2ae455644238842108a4d9c03502b623424d7c54903b214ca4d5c54703ae14ba4d3cb8704fe021c06a4139827223620d8c42f085a0e6a0d7c1af03620eba4d2cb8d059a133c196499f8a8a14e214ac29504e6) (ReplayFast.packedGroup 6 0x9625f5c3db07a12f161008bc504050eae5c883ab178a0eb24a4c8c71192183a4a2c949128a38447098e091bfa2fac6fd4bef91922a8a128c8f504a219f25d7c26d12eb074c131457f8a962c3c63044b1971a12c45d745738afe15ca2b6c57f12e91406280856c8bd310546e7457397de17a2240cbef1f45114e2b9848108a63b0a66fc5731d7d33762b98ebc8aef3d442bb44ed89da2e3a61bc5e1186d0d1e5c78a5714a62b84228834699771d3c65d4c9182923242666c145026a232463b4c73828e31ca4cbc149132d2d6e183837b16b532d64e68ccc964b052465a48479066211c0b1825a941b22f45064a218e32288214ac58b052904ee0ab813a9267152c592451d80b21472114c9330451309e24b8c26979f2f3c5c84a7b94f62e324f1c9e31719059e0ea8167103a095a261c0950985136616784d889e30b3c27848598a0a216266dc6290a1719242854cd9814203a22cec59d1715335e14f829715a72b4c5c54cd59192231c1ce4cd391122adc4594cd1857a0e6a667c5890a5d333631a8cc8999710c415e4cc991122c844aa4cc783f2049a662c67110a61e844f54cc391122e32660cf4f0aed32fe5038a010a5d32f60b7805d80ba2342137c26f04ca2e7a65dc39d08221b7c3c68cb881b72e1c01b80da99731ae43554cb7969e0ec265ac145122222846484cb386b20cd2658c58b0a65167614b859c995f016c0754cad963e22c2655c89f148e0ec2654cae703a20ec2653c52f11a6172e21284270735104e2e58412994b10041e94ca3852e10040744ca184d607fa64fc74f0ea91d163a28974993b22fc5c6451d82b62de21ddc51d0ae21b141f88dac81db0eec5c9885f172101460748bbb01d90136026805103fd2fd679c840597ea3d2c2024c9b80ca01ac0ff406780a6019c0ff472b804200645c582970e5530665c385bf18321a0a5a4c76f1691326638788371056325e3cf879d07390eee79783bb1e61325669f80fb1a7932360298c8c99272c6c45846419e4e19042bb4c918e9e220443a436b836e0ec21b3c36706d62e7a647cedd10c223545c648e19d6223847574c8d80ce07f2645c6750ce61b42644c71f140a2a82643c9bb136132160c88bb7031d320e07b868d170d32065c586470fda30be3ea8c2f0fa531fe38a8adb140a2aa263ec78f0c92297a63dc29701d1189e33586270f1e317a63cc15f02c60e6a5e9cbd3170d31de56d8c7588222a82639c5a114ed0c3e1878b8e98e33bcc1c08ef098df02c41d74c6d83f6018c1004c6b971637ec3f28c699c0a386a284cb871a36142254dcbef15352dbe5898b6e98cf2dbc5c84c65887e231c43a4729845e1ca23b5c76b18c71b643b24c618abe072c29846118c222e2a2e3cb8b0c921e942e349279246249c1ce4c5f924e192428a485d818e032c42e85a8909738844258dfb1c092fc64f789b914ad10d621a8b0907610cbe5c6833117e20cba609c5c11825309e24a83af14e2309a069cbef1f41034606980d103f5317631883b0989719d4339839c9887024c04a88fc85a31e8459c8b04859f0b3c1688b8c925324a45ca4c3194b230c45294c3f80aa1a7204cc8330c6a19f204ac095013130de1a5834f09ce11445274c2b8f2e2c4c5824929925230ac45a4c358f422cdc5824c338b320cd2614c11f03f5309e00183b0978f02942f1474b971a2e54166874a93fb228443a422993fa26f2112cb8b04522f1c1124c218236307e13f81fa983b047c22b49bd917626f2305c8bf0c150a1e14381fa982f22ec43a4c1593de304e59a8b04809f039c02780e298230f7c1c08702864b237c0f983250761301e2578a30838336fc6e081bd03820eba601cb8d059a12dc196407183f601c40ff4c01971a0b1c19a4bfd81e603d45cf4117822e04c446c46618a8a19825fdcb95096e20c25dac06700a607e25b6c127169700e40b18188968f151c21b4a8d870626ba0f6c1ef03da115a284cb7f0a1127562a38b4a932f265c4de49c9939227545d0497397222c4c5b8486797222db4476486590ce21945a34867972a21947da8987176a2a323ecc86515191d163a289728b0321942c044058e8a1012282c50510cd13fe24084fe8adb12042b644078a0a101c3ec8e308ae712042b9494d89022532215c50508551056282841493171414203898a8f9b141420387cc8807101c282840292ff101c28287d91c5515c628284070ae1147628284070a39142628284070a110fd6282840707e91f0e28284070f86381a49dc00b127524d600589348d03219434046a590ca1a92428c86510a1164e43285928bd317a44bf49758bd225d22bbc7450aed15fe3a28f550afd2fd62f48f8c97df17a47c74bed8cd219b41ce42d393aa22c206ccb8707b20362168c2d105a62e425f3c6690cda10fa09ec13d11b100b60c4802d031d2f960b5816f073505de0bb817907352f8e3618e1e97bb2abc55a8ba097b7016c1cd4bd98f3a1e7c42986e505da0e7438b819510152f4e06d8bb301b12f3e4768c4511d52dbe4dd8b6e979338441238e1285ff0bfc181839a9787191c3744bc182be204a5dfcb8b166e1b943eb489b97260ec444d85f897732e4c4be824111552ed63868fc497630a5c12e4baf865e0d661ab8359173d2eb62cc82d706a12eae04980950e712ea604682310405153e2aa854e974f3b1c5c78ee91dd6)) (q (ReplayFast.packedGroup 6 0x9fc5d4416b82d605bc2dc4c5588020f2a60bc401079d249e5c986e918aa23c243ac39d124e21d2568c4c90dd11d1e56887470f6526be1c583c6925b2e3c272830b11590f464df83ef07a108ae394822a9247341c6b547af9be238146a442ef85de0c8461841cd9ace07540e6858b171a059e14b8167111a208c525425f9726360c12f8410839b2e346ba8c31065207346b387af0b0e2e445c98923121e0e2c49683c708022e3a4a9ccdd1da524de5c889cd0c6a1d62496c30b171d248e5c888ef1aca1aec20489cf07960c2c5c747af82da054461889b9172a161c1be87af0f2e075414b8a4a8f5f151420f866117d214da12fc923182d07366ba8c311ace097c0e682a715b62d3a0e6c16d02a226e45ca8547083e2e341948d891b061ebc5c98937172a2e4c0e68953160624b46c2495391de21d420488bb0b0e0df418783c6926f2e444888d868f5f0e743d7816d02a226e45ca8b030b0e13ca3d7c8ef0f5e2e542a383271ad22e1c68647af86fa161c2048b8f06160f1a12fcf191726359c0e68d7518620ca4798816d02a226e47ca8b9514e20c9c5c686a3201a2b6c6748b4f1bfa0a9c3d7893715b6151c0e68b8d160608ec6bf825f028a0ecc38d8c77154e163459784270b96049c1c189af011607f41088ca684bf2e3411d8d7f16063fe42a381cd0b42249c1ce8f051e8624b44a9871d0e3232c4391826b0b16082412f495398e2379c0e68dd512761b0c4a38adb1f9a3abc5c68fa9111a2a9c2c68abf1b3610ac20a8de11be6382470f894b129a36047198a9b19ba254c2808e2f1c3638146f78ddf07e2341c6b549378dd208dc2648d7f0be221d43d88c7715fa1eb23d7cb930a8e2e345c887af16062bf43748a0d1aee22323d7c7af17221c6c2d08d7b179d1ebe446858d1afa0e2c11d85a10a5e1eb41d988c30f5e172c20581271b1e2e3426189371ac5363e3ac89cd170e021c60f4d8d97fa1a72575cb9509722baa6c5c3df079936260e68d8716060e2c2c3852e9b0f1ba43e48d7c9b0b161c3304d83847608dc3744d819046389a6bfc8bd11860e72686c1271a1935f63748bcf10ce08dc26484c30816193a6bdc12704d635e604a81fa9aef08dc2084d75913e2e4a6b9cb95156e22d26b8cc0b0a6535be44f8b929adb1e4c3ca839c98a72e443ac8c5311d935ae69783f49ad32e342e888c1137e23726b3cb8b0dca2b6c5a74d65972226dc35d4d638ba223726b0c095012623b2627caa9189e2a9a6afcadb13da2a9a46dc58b19c1044e0d8811291af235c46d867c98931c7c3554a5594aa312452b4d5d8252049c39a4d5b852e2e2c323897d0886356612a873a9aaf0fec1ec83ca9aab05a40b085b8900709ac0e988028bd30b3c16685e899c70f5c6714d538cde27a26a8c5011c3638ba6a7c0310052039267bc1d30b1609625b7c6e514b517a65b78b908a1b047422b43ad80b62e3a032c3a500ca0eb2280c5e90a01113e2f489451c16113c70f894d1c662544286868519ba25ac76987451dd2260477e8cf70fb113fe2f484fe953717a4286494b8bd2252a4c3c5e9089d135656584d5171921967d484811f6621944c38f9d0fb23e543868fc480b3016446849539d723b5465c894f1dfa254c788896b1e4e1d1479d898119822a6c3ec4cb99daa2e9a484c05f12112cb6093826b15c6022c0fd494393f232e2242cb95024a121422e493f9c3e212c3f28b2c81f303f407c845c84c309844a1893f064935362aa81fa9a97152c58881fa942b134450a8a0708ad2c9e5c58b27184a2c8a6a4c6c31c35351e2a1892098af293c62b8a5091572e4c4be823d115534567dd8fbd14e634526a2cedb1dba0fdc5a64c15961e30526a1c15102da28ea673cce71721350600283b0844f023406f422397160a5c113806f044534ee5c985b319ca191c0e14073972a10dc25b80729a7308bc100407380e6117a673cc5d0b692fc65c8897919cd2cc65f889b90db62cc452c476f8ede2d244dc889f14b11cae050872a9a6f08cc1168b9e9a6b005c00885b89a671c7412c826a9a63191430f4bbb971608bc09b8224869b2e3c1a88bbb069934b65588ad715591e663cc879b073934ae76d873d1db934a65c784eb00be22b2693c29f10a61712692cc6d10c60eba691c6e30d55327626884cf193a2a8a5c0c7911701348656d849b1551347e5c386910bae19ea68ec6890d1e1a8a2f4ce3d050638ea20ac5e9082a2f7c6da4415882a37325efcdbf1b822f7c6d64d1787661b4268acfbb184e3ef2689c66d13d12b362c3837d15992d1e5ca8127168d344613581651145343e0fa83b080ff07ec03f81fc85530b2c22a423984720aa41ce4d0d812609fc0fd8be197c207e2685c27f0321222e5c688af1116237a273c4e709c2295a684c9f51729341645f89ed1a072b6c55b8aac9a030e0c51b4cff82d22df267ecb8f00be10044564c9b8c521452454cb931152314447840c1875e1ca4048806780ce326c02680c098732aac61c8aa099f72e341ed82cd087533e640785cb11b133de7888fc51e4e3ecc79d8cc101a50fc66cd88591b92372c1f88dad0fe933d64758bcf19e70f945c64cf18802077434d4beb85f22faa677c87d081e21d2676c4b3146133ae208875c99d31b9456d8a4e926324c45c94ce7910e219a672cb930b660ec444f88ee99c70f845cf4ce184da) (ReplayFast.packedGroup 6 0x2e3c5c9892900692f465c58bd1172530c61dc85b8982f2e2c5f1c4a10936049c2a388f108c2303c5a34bd18942126c093854711e211846078b8f168f128424d84a5094e128c56d8b970dca27b452a4b3b8a6e2fa42974ad188020f1a01ac4a709461284252849b172e23c44f6803494cb10041e347078db60b7452a46b58db6298c52a44f399c632ca01ac4a50942126c25184a715b61ad409384f30a8e072c4788b4108c214bc5328a5518621b9c37086db113e23645f685b907660e743148ad1050620dc01a818900722e344e688890bbe1c1c0fb868295a32b3c4e688890e0e175c5be8582959f24d45c64929893612845c7892917262c944784a878fbe2a1a564c0390065299e05080e493ff011c1f7832c93cf047446c4929940605240a58d7f05ce2e4c25384a30942129424d8b9713ce12945c684a10936128c2538b9715b624a24f3cb8b13c72cfc6744935807200ca494c6b5024e151c5a38b4108c2299452c492780720162478c1270a8e115a473c12f11b122765b386711055226e22d8acf0217115c085845a90ef2e341f189fe90a32e5429d853701fa117a425c66110a22cea3e4c2f31a0e379c3e6898d080e1eee3618dfa80eb0484642807504010aae15182ab0e691ece70e8de710f11ec66a58b0f01262e423d6ca0111191eae4c685008f37133c0c44799956e27d4551406980d200f463741318b32278a08ac131022a23623a3cb8d099e0caa34cc1271a9919865c9900b168240321c0cef107023bc45c989171de50e065c883811de5193e1798de1126918fe705884a8b9316fc60d85b0848f100434d41f7971a17240fb8c4d11b9090e1238243075d04e608e81388b472e4448789bb11d50d765c88883126d0bce6ea81d51bad0bbe5c58dfd1c122f8a111c54506fa14ba0e6c58706fa19820b3cedb06ba3b72063c58b02da05445c9889f186226e45ca822307660bbc0b381cd0b46031c17981d5171e0be431f838b0c9e172c41a83c908120f944788759014a0254469464f8a8e14ba31fc2f305de1aec1f28c548447031c2c582ef039a168c5c882f302da05440b9822307161aec67283e5081218fc1e542239726227c61880c70b160bbc0e685a3044618fc327839d054e2b6c5a7464f97262e440b6815102e6244444d8409078d18fe17c8b8e8bf335c429645e988be2f4422d44c3971a27346b144b19a0e35aa205c3e3182d059e2d18b910446031c1798d6703aa0bbc0b68b93113e244c25888ef0dd223b4433864f081202945c3840b09861e5c2c58c7b1762032c5c783cb06160be40b38b8c8b47031c17781cd06fa0f6c2c58703171d0cbe01f835b065d088e17985e8818f0bcc2f48223018d097e0698fb284470a9c56d8b4e818f088c17781cd05e617e456d8b4f0dca088c17780c7039a07540b681510b4612dc20f863f1ace0754063822315b62d3c37282f304be18d45c38aea8c7f2e445c9889f186226e453882688bf3314c2fc8c31113e2e4a2fcc16d02a226e45388b95096e35a212fc1d50f5a1ec42f8825e8b4705cc2d1892902521eec26b87ad0d9e1eca12fc16d1726227c4878ad084470bcc11185e91af9088e56d8b4f0dca0a9c17780c705e607540b6822318722d9c5c985f9113e04d449387ab0f6217c4264422385de0bcc0638adb169e0a9c31f81cd04be088c37281d502da054434c82ef05e62b6c5a782a70e3617e234ccaa116ce2d545c985f9113e04d461887ab1372299c3a3463f95b62a9c38d85f99726227c6c1887484bf1354267846e84470c146b381d51ade097c2c6822284bf0bcc177825f1119148655f8698860b2d9c11cc7191119031e17982ef1b120c146b2823905de031c0e6423995b62d8466688bf118a22343aa8877172a073420882391596239c6bb8831076a26c45c784270a42149c17b83db08120f4a237cb9514c222d2063c2f305de36241828d65018e359c2fc8929059a155425b846f025218fc3cc8a71083e117a3cccc31113e2e4a31fca6115922902237c2f31aea0c1431f846f113e2e4a31fc30505e60bbc6c48d651ace031c2fc8929059a155425b845514e230c444f8b928bf307540028d77097e17e20b4c16913cd0c161828b9514c230c444f8b928bf30594135802d0bfe35ea182cb8d060a133a2f4cb93113e360a288c98f09fd0c161828c31113e2e4a182c547171a0bbc0b68151137229c418282cd08aa35da182cd891ace05b4179830505de314c1038867018e130c31f85f109631ba43e48ad0818f3624177879b018e1e6444e8c6484d32e541668d8e818f2d840634223852e292a063cb8f028a1e443cb879b1b120bcc6b381d505de05b4002815102e631dc0e68b93113e30c437485f9137229c40528409172a107c25b85e9172a12dc20f82fb0b122ec4134827718f603d42d480c70196088c2ae85590a2212c422f82cd1ac917a65c38d490bd2363e2a2845e9b1324945c94d87808e19f26c2c2fb06b22e7c26d835098ef31dc6becadb19aa0a9c5a74d7b8e520ebc048820292532e5453089289aef04a409385a29aeb0bc41938c309ad31514166841f08bd35265c8863518a5168e2d18b949a1b341c0e08c95077531a66f386c31bde31a2658c297149531c62a3820095d70a5c0b282730b12098a0b7c12702dd0ca620f854715d50bce179832918612ea62c78d1082df)))) (q (q (ReplayFast.packedGroup 6 0x2841d748d9823e2362355c6df0d5517a62f48b94926b29c4528492b91121d62481cb9312fa2f0a13dc79f04f523fe36d8a7314a923de5b388531055219644f87fd94e222e2106c62919a9031e6d6820c806b031c01a891317251ade0f485be806b00d45ca80c70d6e128c253874910062c3c4fa8b63160a2ce45c9474983aa1e8413582588d6f2ea45c545c39d8e2e3c5c68eb110c22bc2063c4a3018e200a1f7c3ef13760f22246c7150dbe250a1b5c9bb0cf90abe51e8a0a84f7192464d415d853620fa063c0c7006a2e545c78b9304f61294250849b0946057438c8adb17162d1c3728b3f10a62b9c3e7864713710a8e4f686e114aa287c624427b89463442063c4a310062084063420d8806359a103c5b30c621cea097c67115a1031e5c780c717260e2c6b884a310061c6425081d5146e00d45ca849b094a129c56d8b9713da1ad447b827b15b6031c5c984a709461284252849b172e00d45ca89ed0d6a0e2c401871903aa28dc2b0812f053e20443fe884f10aa08344e68ab7111234346818b1b118622f4287873b040e18c435b8d7f091a1d6c1dc82a70762196c2dc892911fe24d445b412f818e2e4c2b08adb094e128c25084a509362e5c6b88035172a27b435a838b10061c640ea8a37025e311c43289cd156e0abc10386310b862c943a482a306d5219601a8b95018e129c25184a1094a126c0ea80390b72046c683826b1ad509ee25384a30942129424d8b97018e2e4c1c581d5146e200c01a8adb0a62152c2a1853f1a1a129c25184a1094a126c0ea886504f635da47bcb8b18822d1c59f8a471a7616cc4dc84090c621cec3bfc3ef13760f2a287c9770b66209c32d890312550836200850f007216e408d8d07041a087c071833f1872025431a81fc8e930e743bf85d1076235d447b45c3840e2e5455b89ed118622f46bf86b706d70a9c2e1848d06d61d92157cab7139a1cec2d982af1706175c47b88b70e9222fc62a412f95b62e4c5ca89ed0d6a0e2c38c81d517e234345c680390b72341c373812f0eca1d740db8d4d07620fbc1de8c329a1b2e544f689cd1112353439c82071a1935de1468262818f031c5c784a3094a35dc5c940c7806a2e5425384a30942129424d8b8f172e27b40ea852f0a9614b46b888030e3228dc56d8b93018e128c68840c79716031c318897d19ea32926bbc90f08020f1a519c635146535c625384a303aa09ac14d82629adf273444488b29ad7152c5908535041a08024c8c335066226445c64d6983ae341a60ac91318292c5659187c5169e2c543e74d678d8a2e141dd4b9d9d8e2e3c75d8ecf1739358e444873888df2e54443846e9a9b1ad46a5cbf119cd352644087388eff17ac20947798ef21dfc1d84ca99c22090c70940c7968631040638ca89a1b2e5455b8889055635fc59284130bd60e72209c50708260e72683c11b11b133b623982bc8ec32e0c34181a903d61d825c1c1ad03ea1d8251bc37d146d05565c1876b031d04de09b8154996716cc4aa4c7b908a20f45d04991808e1d22432cb8d19da138c432899098ef0b6c5274a0d922622845064035806a128c401492b8efa24aa637c1ad0cf531965348a6f17412f465e8839c982f19bc2e8867c981f1f843ef8a3a97cf1a4c1d84be38cd631f2598c88118cd2b3e53883b080732e3401c88d1067e0cc23fbc7f708752646671833490cb138c1ac46618a76156429a449f8a7615045cf407f8a962c8422b40358936128401a81270cc201fc251849f17ce2d8c4328b0517262ce46888b8a90cb208403f46618a962c3c22b407f80fe00d43cb866112262e4a330cc6f172501fe01a807f12262e4a179c2f31a1914266838508889f198443243bb85e6341c1dd43818702198422747d98cc21f624c5c3811321101e68382f3080d25a61c089688d0b0e04342497f9a0e0bcc4c547cd9a0e0bcc3e644039a0e100a49dcd0705e625fa2b8cd0705e615c21facd0707e91b1617986c48f870bcc68387c28cbb0bcc49d400b85e6002c6f18df88c37198430d443b8cc219721f9c3811df50dbe1798de086af0bcc6ef433b87023bf203fc4a1094a129c251807f19da2e3a03fc07f067600d4250849b0f521e9c6bf835711e10cee01a812709362d8c2508a0106dd01fe1f9807f006a1e845c58127050607542a3833a87e700d4093849b16c61284500836f8a8e115c5878b05166a2e4a19dcb8d0942126c252846104020fcc086833b09c62e3a03fc07f17250d5e5b18adb13ea2adc38c8aac867708b45c68ce308760dba03fc03518ca0cec3188095006a31bc3d08b8b03aa049c5c78b8d0942126c25284a709462b6c5cb84e314022cd42a388f1182e07f40fd807f166204341408ce300060dba19dc03518ca00d409384a5093630e42508c17016623c460789f50a8e2e3425384a315b62e3c5cb84e317c60cf419d835706b629545c581df0dce2b3c394820111b209ec14088430ab23612637cb630942126c60a88f098cb2d8c250849b09461c646328a010f4e1ea44788d7f1a05319638c882b10a634445c54c53939a177c33e4a33939a28ca61cc33507de2e3443b8d870661305e093854708c127fe31a883313fe07a433e49ff971a20cc44a89ff0b2d00d65c98035182e2e3a5e8c6d10dc6293a01ac035071612842518547167524a62eb85d107621b445a7403597a2) (q (ReplayFast.packedGroup 6 0x16e47034e618d6a16cc65a4e5f8b162e2c59f81d31af6292c38e8e5d853e21ec0e88a47134234ea72dc97d11e5110e5c68d9108862e3472d8adb171a110c02081d30b160f8c5108c4f09aa373c5c74e5b8b160f8c5c78e5985f20dc25f1c1630b71110e22186e51c862e2a221cb8d1cb22b6c5c9858b1ca62e2c59f8e53171629542218e531716293c4508b8717c6104472a81d31495110e13581d304b2097438e829f189e291c0e88cb71a76191c4ec89db08860e5c3f387ed17ba395a72cc58b171e100441a8389070e31e46bd4e5798e22e5272aca4f053e335c52381d10c8e259c6724e53852e077c5254e51908a32b2727c37d17d539367248b949c87162c7214e4b853e335c3248e189c931fb46384d85810e172a50cca191b09391e26a84cf1a4239164f68b949c87077c6584e41967e22845018ce8910f227c44388b897671b9456948a586762294660418d831e2ecc0c64e3f823a063271cc47f1c7138f663c86ee9c7719cc66a48f78e3223da5a8ce111c350b4e5a88abb108a0b4a19bc599066d38e624f86649c6f10b463c88129c6334fc0808d3c8ccb2e5422f8bcd08b1150627784df177a2ff4332428b899a15041454e2d8536098a145c3e705162482715c4270b9607744d94e2997fa039a712c0a50b5203a2711c6a31f2a2a42710cb8b0e32214c3728b149c330e740c18cea911f2e5455b888e9c2f0a7c3b24e1583ea06b43af488f970e18d44e68b9511122c8465a88b514ba167c2e48683107a175c4478a0a9c270efc6a24d1f950e347c3f14e118fca37f23c2cfbb1f7a1a8c24b84950f09383e55b8d5e9c1b31e412c413982ae04e24eec9dd0eb50a8615080e29c0f077c2c585f89c07011c33e426784ce098a6edc45b18161152179cd191b36376c362800505e51ade35b867c984f29cc6134e019d9e374a6ffc28f1bf32b8c13140d981b22e7a2a8cb95024e13342a884569bef1ecc3618e1a9bdb2d8c56d89f50e3221ea6f5c54b0a611e6e020879a97370c345cd4de9882221ea5a5c4cf1695361e62c8d86918b23146c38aaa9bcb38cc54d4de386b20d3a2e1c57907c2170a638c12718e12bc65c6804115e13786283874f155137266e483569b9f373c1964c59954a31645504ddf958e10d26eec74f08222aa2684c4d5099e34245544ddb9a322e1c6cd86c507762b743df4dd986aa30026ebcae31a0d04f608d813c9bab1f2c6e04dd39dca0fca6e8c7ed0fa1373e19c832a9b9b2d9c6c44a1583ae07641cd42fd9b862e5438c8a15047100e65c682fd00710bd61aa82f49b8f07640ee4dc5954e30f45554dc3956e27b46a38c3d154d36f66c18fbc979707f45e581fe9b771b146f84db990f6285650a8aa4945b338c1994a29945a28a439c4db78d8a21e26d9cbd9154136c60ec85ca8fff1ecc70d86c51792070221dc7ff08751db6208876c9b5f3b941f98f0c86c73b6c1b18edc9b572e741f94d63961e358a32cc659160935ce4448d729b532b9c65b4da78c1e1e940ca8cea990b09ac0ac8c849b4b32a46d1c005086936866df8dc103820ef43bc4b6d9096172a3d9cdf10f65212e1358b6c8a27034c7fc884a80eb144c03a47b39bf631ac70287b29b3f2cdc4a48d9d961e2c126ccce2f0a01020e04188d29b2f2e3401f835b0661212e7d98fc50b26212a6cac4d5189d0cce1998b8c9a8f27b446244f3971a0be42794bb788a20d3a2e1c2811a8d0cd62e183f286670cd45db833295e7172c5794d93972a151c09384cf0b96115a65bc1d1196d364650389ed1b1f2e542678d4c9523260406987d995221f626c4caa1154a1be44f68d8789aa35326c2ca1b0d75057613581d302b9360e24a8497075d35f62eb886c9af709ac67b4d7791122c3c5744d71819e13845c740cf819e13945c74a4191122adc52042938526039a6b5c51d0b71282e5058b949ab71abc36b8c488273078409c4a0b9642282a686c6dd14e629425e1cb13170121de34e80e302562ff224dc26d1145033e5e180cf10ee126c250871916ce34146a64c218a9601fc297811d0b7121de01a8b87094a21da60ecb950a8e30725becb1f168f2c645d04acd88022df4435c5b9078d1dbe1a182bc894f0f8c55b8b21141218943158d7f04c1128e4308eae819f074c01a8b870946129c139826302560a7c2528877159a2f0c38c84a109362b6c5c980cf006a2e1c57540cf97161b9454e8ae7167e01845bc80cf0e32098c14f8b8b17262b6c24c8b471a0610243b783ca819f0a3c43583e91a1a2e3c1f383d9146210045cf83c70b7214fc4cd80cf184135364788b949a1b2e2c14f8cd70f16191c5248b839476308c350486b894a128c62a8b8e8edf0f9c1ec83e915b61b943b28b93167e098c095828f10d6152c29a8b8313da356c3b74b8388be02f46a6486b87c62e341f383d917261dac57385b317062f3c3128095172a17a443580bd1a19353607e8b9e9a1b04345cf4d039716214c38c8a010f4230e2615ca0116c62cd461545598ab233d629f8534855f0abc5ca4ae58fc22b92520c6bf1481311e43e89fc978700d45c384a709462f0a61ccb8b0c22191c619cb3f195633a25e1c1d319c12ea63c6878f07392e0e573849917262d1c350840911252d1e5c98b3f09322b9c69d4b2592fa2f3a578cb8d07c60cb2568c5a90d39250e1e5869b19e924d644f89348143) (ReplayFast.packedGroup 6 0x3fe42c88b5f187a2d5c7638b8f1b3610ac20a864f06de248c1f883571bea25145c38fa910be3f342d882a303aa35b464b8d81100a20446f38dfd05de261c71986c31bde31a454d8e2f08a6140466f8ed3129e2e9c19d896905be1b0c4918d9b1b5a1fd45c389cd10be160c64788e11d723b3c77283f31e2625b42278f0f131615ac27f898f10f234bc17942df873a1db43708a550eca06dc160895f172a3e5409385471e320b7c31886a3076232dc0b38a71168211542fc84cf06fa3abc4ff42df92be01844998395098217d459542a38b62230c45e8b630b222d7c5ab8b8f09fa072c1518b8f16c62d5c5af85910b6231341878c3d170e27341da86291936191416f8b870c52273435a85950d6a2e1c4e6882f1002143c3b0873b0a2e0ec41be86430ac235d22cac5830bae235428b42df972a20342c185d7013a0b7a151c39d0dc229546248129057216545af8b57170e273444482a30b3e297443885d70b2e1a0c50c8283012a1aec2a481fa8b2b2e5426585470d9a1b3c2ca8b2914be0e743708c3d10021db43b28061036e130252fc3951266025413581fa93ff3c0c1c0495f970e167c4dc86310b9124ce5c389cd0cfa235c2eb8cb2872b0e54499488f9e1a113a27ec8c3117a0c3c5c389cd106618d404c888f11ae175c27e85d71cc218d44e683b513fe027416f44fd873a356c2d988f306fa177216fc1270a8e072c22c822311fe28ea04ec5cb00b62d6204dccad03ce093c56d8719111a281c4f68c9315b6079c1278719111a28044f68b95140628145038b87172635fc1da827b1716026c5c38d7f04f62e2c31488c3172a1c644e68e511066026444a8d6d14be27fc0ef88d70bae20ac2c582df10aa088c51d873911e61b6c2a5895d12be209c5288a690cc9026e2a388f103a614c405d810f09ea13f404e8547024e1c8c2c5826b0462088c04d81fa99272a9426a8d4c924f0b5415e441397da06b420943038606249a3a1c08b0e8529de3248a768107027c04149d193a2324a5f3cb3f17cd113e7fc844e9b2f056c0ab839a927724ec27f4cad82b20572205c2f907c6102c6028c54924f056c4934ca19b7a3eea127c24f02b20572641c9d11959299e07d8a6697cf09ec5e84bb397162cfc4298bb296a30e245a8461790a61e2c41543e587ca185c3bf4b518b72172c09c4a19970e16cc413882f0d1e23d2127c24f171d27fe3228a76849f2e3412781e713fe2d9c1f1858d05f231524ffcb8f03ce1c645c68e47049e01041f18dce921b1c645c58b3f10a6291c5ec8b14910f386c3d547af96a21eba3dec0a30f79113e794844e90e316cc4dc863112a9113e79d8cc10ae6113c2028f391e323c8a28bc5b31372221c1d843ef8c2a3052127cb8d1c422e1c0f3824f171e2e342c58871025e0e241c38c7904d6397a127cb8d1b222e3c5c981e7171a388473689ff02c6057c2dc824f0b16077c5c3871915b60be42008ca507de20d41ed8b67189e33346e68e471b2e145c5c38719156a2abc650890d10aa213c413873b143218a47378a548a2f2e546c98c71024e151c05187290a2e1154651800511fe320c5f34e6f8dc23352486c8c7170e1d843148cd50eda1b844864ca18d6a32824ffce6d02c6057c2dc81e704a6162c5c68e211ce22e1c0f38719171a2e4c56d8b6713762a84723887101322e3c4ce89ff008e1004198833f1422013c05285991cde070a738c83508022e3a737c3bf0b6539b62c58b8d1c4209ac4514ca18b661cec6a580950c62152c65083b1000a1ca224ec37d0939101e20385009ccb0ee431d85b90bf22e5272fc1df052e20fa72ec04b03f5026604c8b869c432b6c5c981e717162cfc6c88db28b631c645c58853148e2a7472086e5167e2e1c7108cb70f3a2f6464b86470c622fb455081750fa2201413885b09b671c645c58853148e38844118db29cab2e5455b88890e69393646e8c4d116d392e5c58b3f0dba295416e87d29ba32e2c371878d0fa533a62a385cb0a5d079e0f381590b162daa65ac5ff0a920302521c66b0cde0e724e3cb8d10e23424578499183a230ca431c1c51961145e5ca8127171a133c17c8c6d08aa07ec43180950b32264227cca5d0cb6209c4e3873a8887158c2b484f909e9079e0f389ed172a162c0e98d7b0a8e057c0b185b9197d0abe7de86a31486240a0f3c44317262b6c0f382730b16390c5c58b8f1736100428b8beb1782288415785b90bba0f1c70781dd172a021c585c54716152fae2c581e51506211e2dc83c68a2f390c5c58b3f0b16074c2e28a211cb911263238dd0855f1b9459f8a4b144239520f3c44317262b6c2c58e5f1c862e2c59f86e503ce09ac0e98d7b14961c740af8163053e16e40e88c330bba191c7078e4d0fa1079e7218b8b0dca2e3c2008b3f19d2114452a858b170e211c15781e71c821b9459f8e4b0e2a39520f3ca4b03ca079c5418cf1078e112451985b90a4a145c02d8beb0cc9211e5c386351c862e2c3728b8f08022cfc2c58c7d1cca395452581e503ce2a0c1e383870b7231e402d884718a623425f5c04f1b050abe20089cd172a32d45198b2112fa0df45f585dd055d398e13581df0b16398c6384e6b82be16e2734cfa9172a3e4c3868a908fb326043ec4e679afe311c1ce4e658e2a35fc62384109ca3273455d8e509cbf390c72f4e6394960964104815f02c6))) (q (q (ReplayFast.packedGroup 6 0x3f347c98745028e39a2028cb95051610040e585471422016c1a085cb1aae19842988d4d021e02ec5fe8b9f05220142143cdc314120c3c1e5424983ce08e412741479e32190206cc249047e2ff406c40f798e602943248413171502760f3809d1046027456d81e7049e207443d40d18a96151c4378b94819b0df4381409d95b62e4c0f3824f01362e3c07b823916ce2d5c61e8b5f0b22135c06683b90ad602740a5813f03ce093c2c88b6715b62e4c04d80f7106620040a381cb080213e46e18dc5172a13540938547050e034418683ca813b0bcc200809d061e17745668389070e31e204ecdc31b8a2e5455884fd0a1e27346a1809d0d0e175c27f450f839609fc093854703f6034404381dd079503366bf8e671b8637141d98d13172a135403084010d3a033438183890b9623c227fc8e5142513f604a8635039609fc58544f988020c3c62a80cd0d39135e2c88b67171e326c0528401194603341e583411421104e20082a081ef2e2c13d80f703aa1e2c3ce8d7f1cce09fc6e18dc507662e5426a81270a8e35346c281fa81ef2e2c13d81fd10f62d8c2c88b5f16ae2d9c59f80f7027e052c1dc8d230dc615ac5e8812914aa2d3c20082f3082604a45c58b3f106620bc33c880109f21f3c265895d09ad104e209830f0bba35ac48644139b8637145ca84d51562104c04a863504fe151c6a681fb03b214942874413939a104c09489cd013a132c3678b29072a2f3c27e8ce6882713fc34340f7971609ec0fe887b0b222d9c4e68d7f1cce370c6238dc5076617446898b9509aa018414382f301ee025431a81270a8e353413f8db103f503de5c58d7f167e1a1c20985730dba295451f840101ed15ce51d868d048209c43ea840106bd143e0ee83c689ff175c47286fa89fb1a3c413409d813a1a443478ba1104e2c645e744d78d9e2f3c594839481ef03dc1afc29f01cd0bce1be83df0e050a1e5ca8833024e151c6a685cb03b2021c14341fd8e3e1c84733409b849e079c5c98adb170e026c334866d0da2399c38f882910f5051e56d8061177a1db204ec635139a28ec2da86890d162d1a04dc14703fa2e2c04e89ed172a026c50381e716c616442a38b3b07120e1c151c26b046f31e445141fd813a27b45ca809b14fa2a545018a05140e079c1278b8f170e27345c98adb167e09ec36883b30ba202642cb867d04a2104c04a81270a8e364422c83150762343422881fd03b2075c2dc81dd19a107f613581fa828f026c40681e681ff31947de409d83ce026c411809c81673c441f9888e813b093c56d81e7016637145588dc3172a026c5b3859116be2d5c5c78b87172603fc04e83b90ad6051c15181270a8e072c20082ad03fa175c2cb86930d3a016c1a0886a83fb2e1c4e685b303fa2394479809504d607ea0fec67d012a09ac0fd41478ad62ac426a8b9516c62d7c61e8b57170e2e2c59f8d230dc604a452a8b4f03fa2e2c3718b3f028e2d7c5ab8b87139a18d404c8d1f046e24a20fec4cb0a8e1b3c22a8b2914de0e540fe85d70e4e165a0fecb87139a16cc1d8863104a223944aa409d81fe093c56d81e70166371426a8dc3172a2e4c6238b8f170e273417988f10396109c04e839d076617442e585b903f90bce07f8adb03ce02cc6e284d5049e370c5ca8b93188e2e1c4e68b8b04f60e741d985d1013219f404a81270a8e23c42e581d904d607ea156c7bd19e10a9e02a810101cd0a8e5c389cd0c6a026444a85d711ca16cc479895516321a54200869d06821a6a11bc6471ba107f633e80a3012a234a04ecb87139a0ed42c1842703ba027207fc1e7101a026a059c1e701362d9c7a18b631ff2093c2c88b5f16ae3b1c5c78d9b08561054327836f1a32248c1f883571bea25145c38b9310be2b6c7e6830f117a230c15180b31ada325c6c088051bce2e2c6fe82ef130e38cc3618c69153638bc229850119be3b4c4a78ba7067625a407f8f1912d607f41878b87076a18a41798c5302b601620fec39d054e29540fe8b8f1e223c0c200869a83fb113c7938f3b198215cc69784010d363c0c78683f3173a13fc4c78879077634fc69e868d0d2616c207fc8bd118635b46268b87139a2e541af8d7f0c5208dc2c185c90bae23542cf8a550eb604a415685b30a2e135c34586cd0ca21fec0e140b3971e2b6c5c981e7049e026c15184df09de2ef446188bd189a0c3c5b1859116be30f45ab8b67170e13f41ce850f0ad602cc0f3880d013502ce1af80b308021a6c07f85d70b2e1a4c34e40ff8802072c2a38127170e27342d98595012a18c40fd81fd07620a04118822f000a34dc1d780ff0d3902ce62688c3117a0e741af81270ad60c3c5c78b8717162cfc69186e3169e295451284cb0d9e2ca41ca89330c620ec449485970d261a3c0598401053e039a2d8cfa91372388a2cac8d711e50d7e5c38b9506be167c4af85d70b2d15ae36b8a55057231221afca5505121d6a059cb8f139a2e2c59f8be71a461b8c3e78451113e259c4ae812914aa1f5c3238a3f072e0ec42008003069e241c2b58b950996151c366863d0ff208fc124824306be02cc5cf84cd08a915ae2cf83c30cb5143e46188bd073a16445c389cd106618d404c8d5b11ae175c2d988f306fa177227ecb8f177a2e1c13d8c9b171602942008a1085e7072c5a88ce885bf151c29742a3918622f45b38f4316c6) (ReplayFast.packedGroup 6 0x2e54028810b16ce16442a380d9027213e459d800d0b71036604d81e7171e042c5b38591013a280450389ed172a014407b85470cca049c13f828b09be13bc5de8b9317162cfc07e840101b21b441d985b902ae03cc6b440d9971609ec3cf86490c5a07e406c810d0faa2ff41af40f783ce027450089ed0136042c2c88b67171e01445de8b9301ee1b441d98b950516137c2778bbd140e100407e8389070e16e40ab811d19f203ce5ca81a3025a039c07980f517fa0a1c2d440fd88022e54145870307b205bc29d866501fa14da0b7cbfd05262e7a085c10b00a20a5404d40f78f2a03da085cb8f00a22ef404e89ed172a280c5028a0703ce093c04d8b9315b62e2c59f82bd17162e3c02884df09de2ef404e8a0113da2e545018a05140e079c127809b17262b6c3c5858b051610040b780f70a0e1b441398aa50766135416a85b902ae04740c7810b033238a215ec27f1a9a363c093854709aa199417e83b50f3e192428a862d03f6075c0ee89b30736162c2dc82bd05b60d0c3748d0d078e22fc13042fd8a0e35fc55242d5880221442a04287893e123c33240f7826a03da0b7c8c301ee35fa028c09d140227b45ca8a07171e079c04d8b9300a209fc2a88d4d0a8e02ec33282870b2205bc0e585ed18e215640878211041234dc1fd81e0850f014404e8a0713da28045ca85471a9a02ec0938551013609fc5028b8f03ce093c5c98adb05fa0c3c45f8d7f0166072c6388531046608b40878b9f0b16355a0f0cbfd01d105be38c8adb17162cfc42986e515ce24d40b781d50c222c9c544416f940227b45ca8547140e2b6c6388531021a043c22140b397161e7c32488530c2101460f38719013a28044f68a07171e093c04d8b9315b602cc5b3859114fa2a540b781e7013a28044f6809b016616445b38b8f17260ed409a879518e602943248051171505be36883b309fe0a1c19b82f302de09241c381e0850f1c645c58bb3167e1e2c42986e51016191c5918175081632ac1d88a7b064e2942124cb950cc2100419b828b09fa02ec29683c7021e0d046c6423781e230fa0f0c2731c7902ce0f38719013a27b45028a07049e2b6c0598d7f154a13546a6416f8802078c0f08be90b7207741cd853711260af42a586a1068a0b541df8ad0828f1fcc53683ea8167079c38c809d140227b45038b8f049e026c5c98adb076a04d43ca8c7304e619245c584010b1602cc04d81e7049e2e3c04e8a0713da28043ca8b93026a31cc05286491716162c200862b15b626dc45f89b1154a256c26a81df172a0a2c330822311d6152c61083ad0cca02f443b40b3973602cc5cd82730bba0e1c2dc81e11c7902ce55284d5028e07840594147972a0a2c27e83871c7902ce0ee8846813b2e3c0f3824f01362e4c04e8d1b0a12092461e85910166051c143829515b62e4c0f3824f01362e3c61e8591050e072c6cd842b082a193c1b783f106ae37d44a28de71bde18fc4a5827f16ce3d0c5b18ec710be3f346d687f51a5e0cdc5bf840b1ace0bcc757885b1bee3c0c4a68e3515363374769894f0d0a116c0b78c71045e3c646a2896b1dd20cec788844f1e1a0fcc7728ecf1d7214043e481c1173608dc16a85cb070e0c1c15e445b84fe2e546e185dd070e08da143c27f15b6116c5de8287061e35fc2ee89b31861116e5c58b3f019a214c37286470f9e1f4448681d50fda370c72b428784fe370c6e28b9509aa049c2a38d4d1c56076404381fa828f079c05982490b2230f45b38b63171e026c0a38287066f10041c481e30cfe1c0c1e380c506821a72143c09b08020a1c0f081dd078e2e6c2dc428795b6079c127833701362e4c179828705162e6c2e584d71b8a135461084fd0b720ee408e8e6708b623fc27f85b30d422f3c62288e30c6621941d844ff8bd6173227ec4010e0617e41e383d9021e0d040ee869d023a03cc44d433986720cf41e344f9977a38ac09c81dd13662d441cd876f078d135e1878d7f07721b8473285b90736158463b4413810e19fa19bcdc30c7635fa143cb951b862c846bf86b91ca9051e0f3824916ce2b6c5c98b8f01362e2c59f840104e636cc5cd829b02b22fac41f40cd90a60a42059c1e704922d9c7a18b631ff216446cd842b082a193c1b78b93013a14241f883571bea25147638b8f0136217c7e680b303aa1e7c3ca8d81171637f417789871c6631a413f8a9b1c5e114c2808cdf1da6253c5d3833b12d2033478181471e2231c40b7896d089e08bc7868d4507e63b947678eb91d5e133c17c83368167079c1248b671e862d8c1278591187a366c21584150c9e0dbc5c9809d0a120fc41ab8df5128a346c7638b8f0136217c7e680b3026a0ed40f3824916ce2d8c127859115b62e4c5c7809b0c5631cc052864917161004179828700a102ce6f3827f1bde18fc4a582f31e06135c093854708261b0c0e5816f18e207ec78c822f0c5a35143248d2f1bfa2dfc20583bb18d23abc43c8e35129a263454d89510a0233743428eb912d632e4767833b1dca02ca26bc59115b609fc1da8b951b86135c2ee8387046d135e56d8b951b860ed45c58b3f0bba0e1c6d98c7902b90cde02083e3066d03361ef80cc882709fc1da8adb171619243168e4b03f6075c0ee8401078e16e428e88531871051e78c8ec719be3b4c4a78ba70d0a0cec4b58f11028d0a4659f8990828f)) (q (ReplayFast.packedGroup 6 0x2adc4e6827b0e9e1744459840b171d17262a58d788257074c095858b04e6132c409871d01ee177470744738bba2e3c5cd85b8825701442c58adb01ee2e1c01c812b08e5167646188bd197514b651b8c0d067913f623b846d0a5911ce0e989cd11122adc1358d7b0e3a057c26585dd0c462a9c5038a370a5e152c39c86290e9e174445984fd171d0846606852e82572e1c0e98b6111122adc56d859d16c2292c147812b139a222455b8adb052609ac6bd871d189e132c50386570a5e28e40f784730a961ce4314874f04222e3c03082f90802378a2cec7b511122adc1358d7b0e3a313c2658a070e9e28e429786290b91158617c8ca489e709cc0ac8e2c89af0fd43fa44d39dd20fc21e4c37d07b60f2207bc1d301ed132e1c383891c19130605188d2867b0df431c42ff9bee1ffc70d86c5000a377a07bc0f7171d042e5c682f91c9e0f6c26b40f780a22e3401c858b021603dc17f842f09f90bfe5b184dd09d22e3427e815f171a026c17c84c104d637fc30d410b80722d9c07b40398072042c56d871913da21ea175c04107c6035201cc05115b600e4085844f0e3a21ec62c8a0713f20c3c6bf8b8f076a130463c410b971e2e3401c83e3021601046e787191c8d042e01c8adb0216132c227410b83a60bac01c8b8d008201442c583e3089e269c0af81631c6e31e417f85b919da042a175c2eb00722e340208adb09a62e3c1f1833c89a72e3c01c82eb172601442c58719171a01041f18dcf09aa1b2450384dd09d22b6c2b0433d9b9e1c6468442eb971e074c5c680390b160f8c67082f90666057c0b1833d05d5132e38e89c685d716e41e941ef8aae33d201cc05117262e1c01c82eb171e074c0f7871d09a507be0e98adb10f6316450389f9061e13046bf83b518f2134a01cc4cb13ea2b6c2fa8051171e1c645c68d0909ba13a45c98b0f05a22e2c2af829303a607bc01c846b044900e65c780511726132c2fa8b8d161e27d41688adb0e3234240e9858b00710bae6f68adb0e320baa0f7c233045a13ca01ccb8d05f213045c5855f007204f415185b91086028c46981ef0b3917d607b8b8e8b9b27e43ce86b10daa3122265c0510b9a18b45c38b930b1611ac5038b8d15b6074c38c86c909962e3a2d7cb8b052e16bc15144cb8e32316421784fd0996231c4ce88530bea2cf454545cd8b9a2e3a2dec26b03a6397c2de863d82be2f8a0aec15902b917363168b9300a2162c56d84dd09d22e1c2b0cb8d05f2130404d880f0e323164135861b1bfe057c27e85b9118e267432b85bd0ac22e2c4298a8b0b9918b6028846d00a2162c6bd815f02c616e423b86568c372e3417c82930a6e0d6451645f5955e2ad4217842d181a281c38c88c91376026c57181b109960ed44298c9719aa227436f882f1892209c5158a27151a1aea2e6c719119209ec4298c9719aa37743a7889d07721b7c55a8aaf105e340462488271456289c43345c98a9623f22e1cde71bde216c6fb45b19c722e522c8cf291e7515ce1dc8c4a8adf10642a38c608ad70efc2d445599bce1f3428887bb12750bae4e68889156e21ec5528a0705d6230c6f0827b0c522e2c630857f0a921ce22a0c9b71aca14ee61188f28a6f155c29f85308a4b054c0a68ce684f719a413d451d88c614c228dc5990bc1143e6ea8dbe827b057c09e450996722dea280cdbf0ef2370227ec58b013610042dc883489f31afc37e44cb97160a5c04d85af036103de5c680f705f2014423684c109962e3417c858b09a6058c0af85b908020f1a26bc33d0665134e135858b04b1132e04d880e89830e1c4eb40f780a203dc5b0846d0b1a11dc08543e593760f92248c017002633e2089c1e50026044a246c015001a2cb222dc8bb029633ba229ca050f26356a227c1d311b5110e4a584528837252c4a64415930e25321fdc61b0add0fce30d851a86770cec4b443f186763c421b7c41506dd0fae71a8a9a86af372c1ab41c795ca2e2a09ec1c702790eb66b18b9086bf35dc5c84345982e2e1a197c32f1719091e33882468687077c575434198a62e1a19bc1731a850ca62c78d1085ab05146484135826a31ca15ec145132d0a564228c828273109c09c428b8af20a2a149c4d30b850a1e3c6848c849f28cc5c842498b922e1a108c8c11aa507de0f481f684130ca45ca41fd89aa34820f3c41b16b507863ce89f30dc61c220ccc0610981055e09484ca821b1ebc3d940f781ee0144236858b171a13a426e847715b6391c6c48d8f04d6074c6c885c30216367c5c58039021a057c421853f142e13ca086c1d304d6096201cc1630071042e0e9826b0a5a0e241c38e0c81ef162c38e826b03a6096204dc1631591014656d81e7049e014404d87211186370c5ca81270a8e20a46dc409b83ce01444148b8f021a2b6c5c981e7049e014404d810b03c22b6c12781e701362e4c02880f7021a2e3c1da81570e3221ec5038c2b0b1606620f0c40104fe072c412887b140e27b45008d4d0aa22e5405d854718e214c4119810f042208240f041a3891e12442d4419984e6077c71e83870491055e56d89ed104a21ea086c1e700a220a412781e717262b6c0858b930166079a085c6d103fa21ea07ec6d11ccd03de5b388bf191619d43398c891ccd02f605d80bd01e7376c5ca40d986fa362a04ec1df1c7901460f3809b171e027450389ed1402) (ReplayFast.packedGroup 6 0x12e4135846c8073162c01c838f03aa08945708b8b0dca0bf408587a10e320e2c05e822515c200e41c7823b17160bf4085879d0e3204ac1c5885315ce1b944f686fb171a2e4c4888b3f09ba033448689e312ca38645c78c590fa20ccc40282710b2d02f65ca85f9024e151c5a1810f017a32fc5ec8a5709ea2a9c27b84d50aca03cc249856282572d9c66a8aa50df2361a085cb8b007208941c782fd0476075457086e5017609ac333838b05d200e45c5822515c20e3c17e81d50b6202ec3338ff904d63d0c7138fcd04761b946cd842b1b5a36d46fd836f001627b434386d51bce37cc70489451726217c59f89e305222e3c7638965077a1f4478c87ed18e2042c7c98b8b1b3610ac6da8dfb06de379c6f98e0903fa002c4a28de5088627b47a18fcd0476075455b88890df60aac2a5893d04023c0c0908d4512a21a144b587451cd2330479d8f2707e23ba47698cdf1b3212c417f410b971a3ac4085886109623c0c3fa812a85d32e542fc8547168632fc1748a4f08222b9c65b8b9312ca2b4c72487d085ff1fd417f46d593da2e2c0ea80bb0dca2e4c59f89e312ca2b4a343cb8b082239045c9466784761b9448f8da714022be463a45b18072243c5c942fd87162e3c17e890f17250bf620082fc89db330c459438f8b1600e41128ae1171613b4429871907161b943b28a9d148e16c45c98915167e2c9c30886470f8a14744b1896507620b843688a510b6e06540ba8321071e0c9c5c78463171a29ec46e8a7d114e1e0a311ca0109d116c601c890f172513b62c58039071613b41128ae11716074c05d8b93167e14744f68667197d14765c586e515ce12963e784a50fad13b601c871b0e2a16845c944e997162cdc3728613177e2b9c252c2450dad11b6093818e86732f24287433385f20ce41f1833288c7100441a42fd894a0f1a11fcd45077a34aa112c0390716162c5c9891303a613f20fec93f044a2b1c6e440bb853e292a01cc039019e014201cc0bb0072147205dcb8b09da2e4c343872108da00e45ca84cf171a1c7c5e684cd0b162ce426a80bb0c46118c429871916c62a940fe86ed061e283c17e8b8f04f619242748b870faa355c36a85b1047e2b52231c039172a1c842c581d30a8e09ac332825908c6058c0af88428e3f1e943d18b0115fa35fc46242ff9bce37ec5c5835715020bfa112ce1f1b460892236c46d0e3d1c8601c869e8e3f00e46a646fd971e3b1c4308e008df735fc3bd46cd8b661df4413462380722e5420c86231b1e2e32311c687007213b43118687117e2e2c01c84ed17261c7c26a86fb0a39188e5c386cd0dfa135428e88bf09da188c38e844e8df72d8466d86fa8e3f00e45ca84191a991b2642987190d911c264ed8b3d10ae229a37ec68700721b345ca84d5099e1c643678b8c8df72aac311871b087d1b5e52b8b4f147e0ec221cc26b15c60962112ce1f127e2f2411243fb87f610e236acb93185600e434380510a3b2e5420c851c8d9f22fc5b38aa48a3b151c0e9851d0cc91b3601c8b950d0e014420c8d4c8d9320cc44e44f3901e13ca358c71715cd1a3e2a58b1316751a265c588530f161652343c039172a107c25c8d4c8cf317d44dc46579642195a331c7ab1c22101a32bc63316490c9657483250d7515de79c85768ca3337c769464f9c2634aa0f1c1e30cfd16565c586d90fbe1652321cd590fa113765c588530dca02cc59f8717101605d426e464182ca113a31fc717121518e661286628c5b27044de839c8c4b18c472d461b8dca2b9c3b28475076117d6318897d12a917261ce89c10b7b1ae439a40399ae200e22d7c88113f916763c58a870f8d15ee13586ee89bb270464b8b1488e7152c587852e88d71b945a743f387e615ea216c6db14a1098644f8c56844b07046e4420383a609ac716412b9bf63e4c1ab8def127e381420d82ff12a20fac3428cdd12d63b4c3a28ee9114a39a207bc6290e7100e656d80f70256370c07b812b00722d9c2c5830f171e080c31d8d7f0c56100434d8a0918a9080e2c5805101ee04ac6f6803916ce09845c581cb0a5a2e3c54a830f0abe222455b842d080213742748b8b1112315413f889307ce0f6469b822508d615fc6ae8bab040510b65c3859d01ee2e3c01c812b16ce01441308b8b0396162c6f68bf7152a0c3c5c98b8708e610b423585ae88e727341dc8b8f0802072c296856f0abe222455b857f0cae39545f885b90d62339c1e5805b0bae2ddc239834e8b3b27346bf83b50c521ce42bf842d054516563318c25149114de6358d9888eb1dd43bb8ba088e70c7c45b4261807204ac02880f71bda2adc56d8b930b16208c414847314ee16746e28829104629dc3a7844b140e16745b385f5171e20644118c3d15b613ac13085bd164d09865b38819187a2adc56d826088e700e4095805101ee37b45c98adb0b16370c5b381d30a5a09ac40c88291046203461e8adb152a2e3c2758475061e2e3c6ab826b03a611cc1b88b9b002e10bc0af83e70a6e37fc4344475917a22245c389cd04f635fc36f8c4919d61d9409486b1036e16cc5c388670b921652225cb87139a174404c426182ba074c29b852d111213a426e840108162e6c1308387071216e463c8d690dce11d43ae87650a6206dc2a585430b662ff4312861a84c31c0c297844b01a2152c13086ba8c3735845e945f59112))))) (q (q (q (ReplayFast.packedGroup 6 0x10b6539842c8e27280c38948fb861e22fc1b88b8e91f30a7c14d8a4691e3211459f853503be2e2a477c1cb0de9238e3878b670f911c2e477870b11c623243e448ef9406231c55548e38e161b4462744bb83a612ea470ca0115b62aa20d1c1a317f909de13b892086231d3c4da41c18622000c0e0425b853e214c12d48dd83ca279a462c4bf1189236e5c586110c8e2cfc3728b2715ce0ec44dc889f14b5231617d8b968b5b2e2c04fcb3f0a390216042809f11a50ede2d683b6918309ac6fc48bb95b6293a433c4330b710b165ca82c50e8103564768867012a0352457c37d1721229e5d683ae914b2b6c24c489b89aa1f2455684b71c89223e211874a91032ce44404211842214ca440c91313ea36721dbcb95075e120c1db48778e320bda438c70505ed21be68e80fe90cb09ac4ba48018b2e0944687410b859e042a3dec41d11b115d61be87bc816b02b405a8454891f2e3440088de808f011c5c642338466123c2ba454f84fe153a42dc7a111ed21165a08b9284970a1412587d08fa71b0c5848b8a8e7b151c0e987228bff04fc42240c18bfe03022b1cb8b1686158a255cb8d008e12aa253c4a717210aa61548b948cc71cf45c644078cc6101a37dc13f0fa515ee17c86fa8a7714ec5c84571838a15ea132c2651bfd112e0e589d4816302c45c6410d8ae204321ffc13f07fd0ba60b982e88293052422544cb980a132a284c9250a11215e5908a4081170764045479986161e62355c1650d550bfe25f82fe8ff7245453b46258c4a2e4232bc65717211b263c586c88a4b05b429240d18a920342389c911188d18e64898c2a8923003c2484385985e2e2a044c385011112d618787fa89131c4c244445b971618e43eb4413861a12d2121c7ed048507260e4841285a72c34169427b922a09ea089c00f02250b1e0a2845a83830b1c797401d803a00640e048398046007c0e047818e0a1e022a0c0411335063e2a08b9080ef117403b818e8cb320e432c4831824e09ac0e98d248c432e5409388308a2b188428a4831899e20c22d2cb1716362e821d4cadb1551019e0338b90874b16645c7834f177a0d42038c5a511dd019e2a481cb1722024c1d283a900e202b40334847850620dc12e47cd972a15545ca82c50f99211637087d3143e295a175c40105d520fe20f8a3488ff0f741ea847e876f0b2c33242a99b060aa41d743ab824e15545f0869883f308c40fc42c79e6203b41db40c184d60cbc0604077805a01da058cb91058e300405883aa90232e3c18584e519f9202e2c7880a8f47100402f804e8afb15f44904417882e163c18587a290170c2c53241f9812207e2400cc1b115d1cf61d8873d1af91f263e48aa4845708ac5c547ff99960e6a044c08903c51fee22888ac8bff071413585fe8d4f2adc3aa460b940a2b6c35342f793da0bda2eccadb1402182a244c7a7091100ae5ca83af05921762013c02b004e0392300c6b70c011fe65c78bbb075e166416b834c8df30c2437c47eb972a12e4286c50d17290cb65c683a5065a025470147e3909e215441347d38dc218fa3e6cb95024e1d023e4cc5b15451dbe178832714a511363b788f908991e3614182730cf91aae38e82f795b6313a02ec39b05ee01721d3c78d0d5501765f2805c85df37bc1778e0b127d01ae5c38635137616fa031c06b00c60e9a3e3c30f117e1a6a268c9cf19e50bae1cd805b009d04de24183af0e5204da06bc4d1157e063a029c2eb00a6035a3e1cd7317291e6618782f90f322e32086c9230a0a36d46e48df10f86043420347bd87be32923ddc547083214ba393c401121117d64e685f48cc71f3433140ff81fe3eea150c0a30541191604387268c3f090430f45158c8a14523d9cb8f06922ffc1a747af972224744f047ab86d2233a1f4c3e91745022e00683830116234a266c8330aaa02441418cc687f313341fc46c58616091a2e1c26d038a2ec2203c9230a0a36d46e487f50d8a170c6f387cd080e1eec3d547a5897e2e623d1c4b917311e4e00c801b003a1d4a3bdc17709350b566bf82d507391dde0b484bf09591dbe3f188fb089915362a685748b3b24042ce4761871e019a393c127183d16162c384f686db0db45a640fd8b4203f21ffc5c11a450d2e1ff855d0b0902a61a580a911591c862dc842a840718a460c41718b0e05c4101471f8fd60ec237dc3e30b72329237cccff07351bb65a487688b5f27c42d746d796261a8236acb93167e240a343c45119f9199e08b82d7075d019e3948067075d040653381008437086c10a86f48c5b05c42c784ac80af015c1a5427d973e34dc13e81fe8b93032c038453b8d4216cc29d45b1885207ba09dc1d7027516764828ba08acb1f443e98c41171502060ec80808ab3023406e45118cea19cc31644f786162a3a27acb2116e113765b38cd5136112c62e7859680cf0234033449385660b743e8446d96421722225c5c113f90cee2c4833a80f32e5409286f500f211721c7c22f071d029e05380ab069910ae20083c6871f049437a433b82e20a6c5d743339c360faa121c7e91a82090a17fc4d5099e39146e242fd940e2a82174c14f0d7e1672155c82510522a8211dcb870cda112a080c101075d00e60ae803881af01041f180d6844b075452541fd98a224da095cee90675033e0678050821f15644bf87e50a21042e4448d4c817b) (q (ReplayFast.packedGroup 6 0x27f2036c037079e107c5c7858701022e4c4958b8b0166178c323806d0cea170403888530dca2e3c25c8a3515b61c645cc8da880e319d41878309029215ca036cb93079e107c5c78587061628d418585e31716191c20f8587097226f456d8b970e3228040664037879e107c5c7858701020b3c01b82f30b0a102c5c885191a6a2e34444806c80d32e3c2c3830b18aa0f9c6ab85850a3e107c004806900e230742578d3680e32e3c2c2851900d2047c4774009854a0022034cb8f0b0a14ac28c838f0b0e0c2c62a83e71aae147c200872100e2016c27184db0d3a1ecc0d18bfd00d204ca038cb8f115a016c13440378ce619d42e08b93124a2d9416783cf083e01c45c980370ce619d42e083cf010200044508229058e2e3c20f82cf1722151403640719896185460985c9145e1bec0948457097101b63f586f8806f19cc33a85c1172624945b282cf079e107c5c78587010224ac5c684b705f621241ad835500e210241d18c130b9200dc517843700e604a42d480db1726000445086e9014a03ac02d833f073601b425640db8912312a038cb8f171a0b3c1e782fb096e21241aa835b083e161c38c8b93124a19d4338867316ca0204038803703aa1e5c3d08b8b0a8e1ca43b0838f11de07c442e862307c6047c28f80db108501c64958b93124a0c645c686730cea17045b282cf083e01c40e188a11896185460985c9145e13c421b8073112e04a41d785f107fe0ef426443a383aa1e5c3d08615171600042a387290ec20e3c477885d023e2f6c34e4037971a12dc2e082cf083e304c2e48941145e2e441f6803684d30e6c69a87fe806f2e445c6807304d200dc5a983a2879f0f3c5c745c98a9615142a68b908a4716a406285c8879f2d8c500893d04722e344d6840a810f0f3c29183ca810300540068a15010e02041c4867e9483017c15040818bc602941c48080946700540068a150c8921ce7268b8c8af32acc43943cd8af20f741e645ff972a0c340ee85cb0a19052e0a587a70bfe2c12495cb3517251d9e61380f28c132c844954149829618240a446d997161fa43b386d900c21f4405280ea945b074c298475b971a175c0fb867a856b0ad4160875a864b293419245398a92161c2148538945716243bd462387c632922becadb0c450b0e5ca80150586364a2a9cd6d1752390c5c542818aa60a041ee857c944b2d845e14a1f8602161c25644338866341a50ccb870ce2026250bcb730d05283e200837d07a516fe04a80870b7d1fa63f4823517151766185837089832d842ec41db83b61302504c38b122614ba4ebc8b30972275a501c30b06fa10aa251cec7171e253c4a884a319b927fe18782f90d4e2e3205fc0bf0646061a01dcb9107be0df401d409399a62e32033cb8d0a8e15244ff8b9480772e44033809301e200ec06f49ff956e13b45c8498f859e22ca4b2c3e305f2315243fcb8f08022592113c0ef044d1dce6d68773131d0a665c3867105311b1e55b887f0d8d27ce16082b30ec527c61358e0c93cf0fa438149e1851e099a4ebc41f0215031e063887893ab26ec40040078b3a001c1b349d18e322d9c682413b885e04ea4e7c547083214d24a7c94f1d8e3b4a4e3c1dd0ae9098659f826111ed270613d80fc843310042094217842e086407147f592461fd24decd550b0921ae16788f285d320cc31a8b2105d1104e0ee841310d526d633686691975111e02f840101c511062208447031926ce2008bea92e32d9c4b849a795b61c646ca49a5836a1da24cdc30f117e2a3c5c74997921e321a4c8cb671279263e6da8dc8931b10045c748b5916a2e524c5ca0715b62ab2101cb87137619ac101498796ce3354368893c9263162439046bb9262249440540d597221aec26880d491970c2c17c8b8d0fe72d8c3f8ca010471153659a891316090dae5c588530e32188a14cc36b170d0a361468299173d04ce0998d370a991afe5298c5b14a10b765ca86bf05ba1fcc3f88bdd119525fe7048e1e92eb38c46d24971917e1a9a486c9ed15b6295a376c7010dd9081610287688dfb0c2c48646a595b62dba306c8bf1a8d160655c860c88770c3c17d8c58880b3b1c66f8ed3129e2e9c34283f11e4e25c43a289811e7633040698fb31f8a164c35283f3087616047e08faf1f3a101479c86fd1e4525a6193848e8e571cac5c54965971e0b646944963859e033a4afcb571076274247bc3b1150e229e32387da8dbb1b7453189ed14a521ee64b88f6835f0f6c6ec80c080af2e3c2cc84eb00ae229a090c023003e04840d78c84901b35bc5c64807900e203443d490d861e0be448648cd95ae2abc62748b5916a30b446646fd9d721bf4786494d95b61ad2016c1270059252e0928d38874b2e3c17c83a4927f133c605848d16d91e6e093879a927b1c6456d8aa09277135425b8aa88d332e341f680411349024634c8555024e024401683b6926712dc01a84ac924f0afc4934929908a2ce429a49219226245c16f491f8ba2334a473cc6d00ed046608c88e6921b370c5c648c588522312447c36d0f65023e498880a806f2e546018b8d096e00dc047888e92173c343278dd29213047c00b8a150a8e31b2482c5891005240e0108023171e0bec2cc82d709c20d323e7c39d0252049c31f89f3172909163eb82450f9d24064228b350bf10d2e14c84e3069523f64898c111721) (ReplayFast.packedGroup 6 0x69c0d283490d7e1b5419383b1092602940714069969e10d4527845116ce2d8c1be8b9110be3c0c78c83b30b720e2c1c4878b1bce20146c081d51f52214c7fc858d00c205d46978401019a0cfc0cb83bb0eca0a440e88def077a25f4323806d0ae610046f3865d15b62e347a180f1047e008c03c8401171a0c2c034889300ce148a03cce0f154e2e5426a85470b9601e211fcec7171a08fc2c28eaf171a2adc5428b951f2a3f341c04585954e223c53d45738d3a08f43e88bcf0fda152c37a811a88831da43ae8d130ba627ec5c38043036a1102261c4c3170e27a42e8806108020a846748b950dfa24342cf83d111e90a8620089e700ce094433e8cbf1b5202545a78a570542234c1d880a50925130e1d98b8d1afe2b6c7208719098605d427b89e71c1e019c5ca8ce90c89130e372885308020f1c18386fd172a151c519818a8883365c08d8d0a87031e141c0419780c211441be8b91076616e41c3838915b62e344088e0f0a422a9c5ca84d50a8e172c08f8d9713ca143422e810b025a069c0d2819708820d242618b86869310042288349009e0db20c5c7690eba344c2e989fb170e010c13f81b51b2e062a2b2c39d0a0e348a257c58b095d157625c8d4c8a832cdc30c422b862236dc64a850e81432e2c050822a875b27341d645119a562e344308b8e8a0b35145c744f1858e1dcc6cd43bb9b5a0eea276c3a31d8e3b3a11bc401046d00b6135802c89cf0594135826289cb18941484331971a0d54164833089b70c2c272862c85db36ec5c282ec895b162420f84ac89af2e3c00b801503ba21fa264cb91081e1cea216c28304fe19f2023c5df008d08f611e82550ac90d5e528842d159d0b1e1638dc906ae2f7c3fa44af8536095a253c6f30055112e6db8886886f2c3c0438c3488672e4459088ec8817017c3ae440992f611d4366440788f622b21ffcbed106e1eda184cb8f06121d341cd43f5911226dc46f416f87b205ba1f8cb9f1a6e1ab21f5c45d17e611621e7cb8b1bfa1b0c7028332877703346da83570ee6366c26b424f9722222459081fd049d0e8e77583f0871f337c76a436f99ba253a1afce1d07d50cfe1b78df286330dbc6fa400b86de002a188c3bb10f10bb61dd8df0858f248c42c42c592461412161c3df094d0afe3ad8b8683b700340ed42b98b16283a15bc0130f790436086840685672d9466242a58e02213c416882a854712e464e427d8c122e42134c30b13fd093648d8a24848f0be4311416182c210ca121cdd9171908ce21388dc84532cd44784201924a23f20f8c4190895068e48a8d30833b1b1c5c64181942e2e1a008c011058505a60078908829722f43894149922216ba099c78f0ff5036e4978c7c819b0fd428240ad971637f4361897e814f2e2c6fd87e512fd023e5008ccc8117157469b4027804e353c0c3408792262e4a040c26b0c0501ce4e685d10f1901c61bf874280db2e1c4e6880080d30c2c62a403d8802290201dc013011500060008b8e801306a463740018b1620940008b870ce219a43368b930012232c123812f1722149c28c803b00aa016c39083b9007a2c4c587811f01fa2e342678d8f08ba0b24418403d80022e1c4658b930802197c334866d0b8224ac5b18821160900ee0008b87119604bc1c48d35054600045c388cb025e14ac28c8401048e2e4401d8009125601a401e80a50bc500f60758b8b0f422e4c31c829b11f2093468187c50bc200f41218127040101a620080e3014a178a01dc8cb12562e4c004803b0a8e2d8c1df8001170e19c420086690cda17041238087025e2e44293852b0c7201a411c88e10db62b6c5c684d514ae296c3c988a1073a18541f783b9091200ac2dc8129056e323402d869d0f8901a61df85c105720acc034805f0536013c03688a1141a2e3402b88ba80db0e7430a8c4880d30acc15c8a7314c62d8c2e0893d0472238456d8489171a13544f9839d08be018417683170bc100ee0048001170e19a433685c112560c2c20f812f0a3234d41c4803b0db6298c2738036807700ec53984b9024e117201dc41f06161b6c2e084e7006d00265ca8001170e2e4c5b18799048e2e444108c1480032e4c1e78587171e00245ca800100760bcc5c88b63182900ee0048b95171e0f3c0408b93124a01a417d8309171a0ee401d4069879e161c0008009172a2e4c5b28c15172215d45c7403b9896228428840018f422e2c3cb87a70f522bf40048b95171e0f3c2c38081172600ec0a28001114205a40368229171a1be425f80690a8101b658187a70f52161c1798b9105aa25945c6403b84fe0e74625819d0302102c01d830b08022e3455b889309d901a656d8cd5062100de25c81690959002649583cf0b0e2e3c01b8b9301020c2c038806d001224945c989a3133215d45c8897d115623ca004c3bd029a054c5c7858717260bcc2c2808f081631546ab84011722147c28c852b171a0fa41f3823712fa00241af853b11e60e3c04a823d075e1ba42288069014e02b426d823304f901c60368071171e0f3c2c385851a6a02043bd40718cea19cc2e08b93124a2d940368037079e2e3c040892b15b601cc06686f9077201c2066c4b90b82107c000839d0c2a1bec370814b182617240948a57058a1d0422e8b91057e309c58980190e5223ba039c4b9083e161c5cb81691a6a112a038cc4b19aa))) (q (q (ReplayFast.packedGroup 6 0x2d8c50389ed0da22e5405984010bda087411080e28197214c56d8b3f0dca12945c680cd169e2a1c0e58707076209c43f38255050a295c1cb8235149e11440308719033210042f7856701962adc5ca826b18e1032e068830f069e16740658a5d0cb6033c5c389c90786258434d873a81970e5406540d18802293c2288a57171a2a9c4968a030f661d945c8859d071a1e0c1e288df12c222241ca8bce819f100406c8c55135e0fa439d40cb935e250a036c5451675018e2c68b6316ce0334372871910a62b6c3b482bb0eba2cfc720840100f2018c0658a0713da1b445ca80b300da17b2065ca4f094a2d3c228869d042e08d454383b110220954072830f18aa26bc06880c5019607fa031cb630b1a2e1c06786d100c6077c05940cf970e16345b18b5f16ae2d9c38c885315b61b9403c8401019a1da417082bb0eba2cfc7208a4f094a2d3c52b838d08a208d454383b1072e2044142825504e22e844e481cb025a20245f686b3007a01b41dc85db067a07745c888ad135e21ac067412d88a22e1c1248c190d060a0c0238c71036a2e5437e8e0f115a23540d083c30322258428a87ce80c7281c4f686d1172a09ec1118b90809f16345af8b6700d2033459f86e515b6214c5ab8719029e291c096804f05e62e4420081390e32214c56d86e500ce16345b18b67171a01a403c8401009e0bcc5c8812d148e2cfc72081a900c6293c228881101ca0c3c4cd8c4d096a0f2c4498389116e13bc26f81ab03420f9c444816f088e039c5ca80a50192184446882170b96198209cc76905c207ac0fa877d00c6295c1cb82f317222b6c5c6878310e6062c1e28889149e259c5ca8611027200f420940e58e322b6c03c84011c1e14845538b9509aa039430880b3014a18fc0718129033e066c0c640e5807a04e410c4063952a29f453d404f971a2d9c2c68b87009e279c4e688ae809f16345b3806900ce2e1c2008b8d0bae1c644298adb0dca04b40a680cd167e390443982cf0316293c52b845100c601840d6804f171a175c37e85fd08021a6c1a78b91120e2224439404f830a19a44048bed0c7e19ec1dc81290f82039402786c0830b2e545c68b870bae1c644298adb0dca04b443982cf029a060447a8683050602542a3812703f6075c0ec80e519e2013c5c840638b1a2d7c5b38b8d00d2019c06686e50e32214c56d876905c205340a886ed167e04b45c385d70316295c1cb8873059e10045ab8063030a1bf43604063972a1b940a6815115b6214c37687190ed21df40fa858d16be2d9c5c6806900ce03341708b870bae04b443982cf0802000c0a78e4116ae0e5c0c28b9109b20df42a2869b0f8e225c44c886d15821b2c3698a7d0bfe29d41da8d830c7e018c0ab84cd0f8219ea0c5ca9514fa21b20c2c77d03ea1c644298adb0dca04b4523814f167e390413d83c517a20e744b3896107721844067803d03ba1a1a096c1b90409039643982cf172a151c1878307061a077456085b9142a1d5c3b3404f8e32214c523892d172a05341e388ad135e16e40d581a100a223440c2804f0ecd033659f86e515b6214c38c87c50fb6029420080791421019e0348b3f0dca2b6c4298719080201e40c58b8d00d2019c5b180cd07160ecc1be8b910e32214c56d86e5118601e4200838707122cfc5ab8b5f0b1a03942f58175025a2adc53e8b95094a172c03685ec825b29ec2268a15025a2cfc15d82e11a760e4c1b98ba10b6e1c7a096c765025a2b6c38387e913da2e5413f8c70825b065c44f812c832f0ecc1c38a150bd60df45c8838b171a230c59f86e50b660ec436a824504aa065c0368bcf140e37aa072c0cd070e019c2c680e483171f143ed80a5142104b619386be81cb1c644298adb0dca1d741d984f2819b0ecc5b3840117d61c644298adb0dca01e45c688c30b1a2d9c03384f71c1e2e54381840100d22d8c2fc806d10a61844052858d16c60ecc07580c50a8e329a03cc0610815019e5c688c3170e100438c8e41027e2fb44f4806109fe17441d98069167e01e41c4838706fa16e450a8b91139a024c5ca85cb16c616340338535167e1b9456d88530e3201b43088245094a029453e80e3062a0ec459181a513c901e65b38b8d11862e1c200871913d2018427f85d10dca2b6c4298b630b1a01e45c685d111860ecc0e58a15048a12941838a0714fa0f4418a88b307620b3c51f82db0d7d01e603c82a10856279c14188330dfa019c5ca8cbf0a6631c410a84a480f32e342e888c3076633a45ca8ab71c1e20345018b9080db087411080e280d32cfc3728adb1c822e344298b6716c62d5c5af87190b1a07543c5879f0f3a207c4028c971afe13fc1d984c31c82325c1d9879f171a1e746bf881f0dca2b6c429871907120e1c2dc8441171a1c643cf879d1afe390464b881f09fe2b6c3728b3f00d22d9c5b1837d1722217c7818f191c82325c1d985b9070e0e2c1c48b8d0e321e7c3ce8d7f103e13fc3c588051b0207547638b3f0dca2b6c7d488531e863fe42c68a0713da2a5c53e82af172a3e547e68547023e14d40c5806102ea29ec20080791d5e379c32e8d2f019a0cfc4a2841500c22e343a883bb05de37bc6f2836f12a61a144b587450fb2034c6608f3b1e4e134c1d183f702ce0d8c7678da51d7235447028dfb04360874110806d0b2e03941df810080f31d945a889e5025a) (ReplayFast.packedGroup 6 0xf04195400d9bfa2e546f38dad1b36049c26787f51b6e007441c801f075e120c164854708a90006006802909822e2c0068029171a00045ca8b610e0a280456d843d12760c3c5c68b91059a072c2a3837d07b633ec4ca89ad016201941968729075e0a0c0928bc480032e3c5c9800d00522d843828b8b14022b6c04788e1087a15e40158b8716c2231c55e8a01124a20dc0008615054a27ac2a688550fc62c1c2dd8ac50386029465186970406165c66a8731091100ae5c58862805300340148abf1716280456d864b10c500a65c78b8d05f201245c58863172a00a45c6800d14022244015404987922e42015cb8b0abe2e5420c81cb0e561e4c01540299716218c7d48b9310be2e3c5c682f91d623d0c00682c51bce0cfc20182ef075a37bc1e784431f9a3e545ca849d1e323c0c2028fbd1f76125c24a8001170e20dc17c8b8b03960a5c2008a6506e2147c3958ca11a2a01543548101019900861c481ea801b00a45ca8b8b03e234d4006401f97160a5c0e2801f00421cac5ea80a0805300a44318b8a805300a45b08b9314022e540938b8b171e08e449e89a70a8e2e3413581cb161600444a58c6d004f2b6c59a8a01172a0a5c71e8401076a012466a80270c161b841d7845114aa02d4164849505e900a65c5802910c500fe2098b9480532e2c38c8b63005200fc1358b95024e2d2c21b403f8f5a2e32014cb630e322e541628de7067e100c17783ad1bde0f3c2218b8b17262e3c7d488cb0f5a238426a8f19035e2e4413581c51d622e347a18b95024e3f347ca885f0742151c7818c6d080a328401f84010052061a0d7c1c5171a15540d7444d8e5e385c52543a1838a155413583ab01820e84121444b80c21db2223c71915622b5c367421d88d211c422e401b9bce087400d8173195236842254441838a07aa20ec26b172a049c04d879315c6107463683c2867327545c341679bce34bc6fd8dad1a32366c3fa840b080637bc7028b8b170e221c0868b0902ce0ce2103c207076108ae5ca81d3002209ac4f8804b161504366f38d9b1b5a1fd411584031bde38144438bc90219102e6db8b8504550d7e6f38d19080637bc70282c5067e0bbc5c3833306be102c06341eb84d638f209ecb3f0daa0e2c5048b3b03aa0912006c4190b1609ac09e81eb001a027221bc419027a07aa205c16712e90c465ca840b0c4109fe2c583c8845734645c383111b6d04366f38d19080637bc7028b87021a054c0b687d304fd04366f384031bde38146d687f50a1e08ac086427f8f7e09fa086c10d12ea221a188cadd062208ac0b687be8673379c6d688870672043221ac0d10a7110be55c87051551104e49f8620881712dc2aa884b091a108a204c58b06c5100e16284f087ef10443d643f585361e8a1f5c0d31f3a0e8c1f583f487db2ae443843bb9f9a164a076cf2f01da0eea1e2c545070608421e1cb95099e129a0e0cf0d07ee3eec7de849707861d1479183c51982097c4c283f707463ef41fd8a73072e07041f643f787863c8c3a283c507ed0ffe71d8c5f19a90fde4c08cc10a250eee0cb8eb907863b3c3a2898107460fcc1cb85931f8a097c66086bd07763cc479189891215085e4b586bd0e8a085a1facfc507f6164c1cb43ed97ea164c7ce8b4487d712047da40d381a6260a1e2cf291e790f0e793896e87773c9c79e400b8016251a1d6c00b12890e8e7fc8680872f3fe43fb42bd857a2e42048c09117290e5636885648727003c6eb438f92ee102209ac795026901960328b9083fb07f45c841a18f2206821c6c55d17290e061d68b90856f003c15b413f827e2e1a1b9c3eb17290a0625e828082c3075c0b0423382be08ca0cfc19f171d0d8e0e987ba86932b6c38c8aa8867b29345ba42ed82b60162170c53d0e7d0b6e06280e8857b25f4319865704fa245c4f3418b83162e5209ac66902690aee183830d00790a862dd84dc850b2e1c4dd8a1881ff21bc34580fe80db0df4036427f8622221a138c2bd073906365c68b950f5e2e444448b21136e2adc3a7818d064909565ca8b2108de26e44ee423f908a17e210ccadb08d5059e69f86931a79043e6fd8b8b1b56374c0b3810f02a6086208ac42f022900ae5ca8547047e00aa124c7190c2d08fe5ca8547090908861da8cd4843b008c010850482e705b40b985108037006400d850484370fd45c64219992a193a10bccc11ff22a42102cb8d00820fb4166869917f21d1a0ffc7f51b7507f63158915179d07ae2dc81f083a326e435241b5937e279a027c04f047106b6411881d0f9106ae1858587107d00f601e839a83532e444e682cf03fa2dc20d3c8e90131032e5c88913019506965ca888908d9066e1858a3482cf2e3c6e98dab02ce066a0d0cb110a110196166854500c9067e32880e4832f3ae40cb419b8f7e043a0cbc38f09d906365ca8b21123a103c3a785bc8317109c28641858bce12aa018ca070e3a12a45504029805200c434e4145959612e43aa413f827e05141ff416f93de10da09ccdad0776100c176412d86fa0f6c2b040ff9a3a1a8c34880fe81cb134c5d283a281b3243c35040d18ab6155c5cf40cf970e03bc2ac40cd8d3a2f1c07540cb8dae2e42034cd7f0125019e0538de705dd018e1e389ab1b8e0b7a027cb8d16ce2d8c5ab8b5f0b1a01a4033804f00c6032c5c6806900ce013c03180610b1a)) (q (ReplayFast.packedGroup 6 0x345c680110136059414b88c0801b074c5c88913139a18941358b0b18e20254394800314750006000800d003e2e540e987bb04d6132a006c01f00022e4c0068b9503a634cc59f86e515b6151c731826b0e7a292c14f84cb197e1124148401f801a00045c98b8f004e007c09681d30a5a28dc503804e803f2e3c5c38b93004e10040068b91139a214c38c8b950a8e2b6c3728b3f00f2007c0068adb170e2e4c13d8027139a2e540008547171e15bc20c8021172a10640a5871910a6291c54e8b3f0dca2b6c13d89cd0a8e07540ec81d7164e09140ee83b1195616cc5c488830ffa22e45978a451b8a230c0cc83950bde04a427d837302ae176c32a4021939e119c23b847b165e22b418782f91b8a1b4433285d1131d007e0e9801f117e2d9c33886cf121e0bf44cb870904d6135455d8b2f13b22c2c0858935012a189430d897b11e5007e7a1800d0dca214c38c8adb0eca291c5c98b3f170e2e4413d8027139a217c78180011f9a3e545ca8b8f058a379c19f840305de0eb47d48ec703a600846fd802b004237ec5c38b930002003438c8853004e2e4413d8ec71f523d0c3728b8f15b601e40a58a47167e100442f8f03172a151c7e68f95058a379c19f840305de0eb443082f900523c6400f803f1a5e059c1af819f0ca2110c251812b042d00ae757804f0836281c36889211e320abc0158d2f0946254c342821709a603940b9810d169218c409f4021970e2e4c000800d004e2e4413d81d3029627345ca8547171e01240e98b8f05f200440108a648093013c5038a050da217b45f685d1042a2f2c6388095085900fe37288530e322b6c3b28b3f170e27345ca85db106e2294128812710020a4449a8a0706e500a633683cb17a20c7c5db4027804e2e3c0968b8c804f0004006885303a62e3c2008b8d05f21c645ca8adb0dca01e4013803f139d009e006885315b61c645c786e500f21d945238b93167e3c0c1628de7067e100c17783ad1d62106c5c68861170e2e440148ec712a21a14487867116ce10040138dfb04f6217c5ca80010a8e3f347ca8fa91e32007c015896b12a6134c35e856d13020e8c1f983970b263f1412f85771e463c3419a8167106e2294385862f0ee234ec55e872d0b7616dc19c403f88ee101a014cb8f08022e3417c80271bf62e4c0068b911e060b146f3833f08060bbc1d68eb10836214c38c80011f9a2e5456d86e500f2074c015836f0d0a00a44e7847708f622b2015cd2f06bd00a64298adb0e321b9403c8a471e8610045c6885f10c23ac45ca85471f2a3ea4763895309a63c6400f8216804f2e5400688530e322a740308b8f08022844109873c803f0be437286a30f0a0d6c1a7845113c6281c09e400d972a00045c58b8f001a007c729806d080201c4503842703ba0c1434d401f972a00045c58e63001a2e545c581cb0a8e007c1828cbf070e0e24220401f972a00045c581cb170e00345c98f19171e100438c81271722273442f8f030c6e2b6c7d482c51bce0cfc20182ef075a37bc1e784430a8e3f347ca8f43052e09ac43281fb18da252c0af81630a0a16e40318cbf106a177467482fd100e0aac75785bf16ae2d7c1b780ff0d0a085c2698ec712a500365c78b8d001a04b45c8400d803e2e540008b8b0c6e00345c68adb170e072c14b8847172a151c09380111cc609ac0f58b6703f60ed404a870b0e6e0a6200fcb8b171e2e3417c8a65070e0e24220400d971a007c5c98b8f00022e34006890f15b62e345ca84cf0022049c5c581cb0a8e398c17c829316ce0a5c135873d1c7a21940fd8c6d12960ed40258599194a381c59d890107ae022c0188cd50c1611441a680bf00a1007e01f8b90801b00445ca81271716072c2a382f904d638f472e8a648003007c5ca8b87000201945c8800d00562e4c0248b8f03ce13045b08b950832074c2a3826b0e7a12344f88c790e321e84429802701221fbc01482a280cb2e1c5c98001005601245b08cdb02960fda024cb8d003e2e5420c81d30a8e049c1358c6d0f260f0a015c01f04d6074c5ca854700561064024871916c61eb2024cd7b0e3a057c0b184cb108617745008adb08ce2cbc553402b803e2e3c2008b8d106a2e542a38d3507121072013c8bf137e24945b0867110b6111c01389b08053281c63c8b3908b61f54373864907260ac421f4027905e20ec2dd401f972600040068b87003e39045b0808f0c1e074c5ca854714022b6c093826b03f602542858411004e16b200fc001172600345c7801e804f0a7c429825c803f074c56d8a01003e100441a822b0f420daa00fcb8d009e35ec525871d053e1eb457e85ac801b2e5400681f11a6a07c40e2826b0ae22c2c0258c78801b00340008b9316c228040478e410c1e2ce43728adb172a1cf411a88630e32214c4538290801b2e3c0008b950e7a083c119826b10c6228c0b1801e8003379c2018def171637f43618e0500023544713871916c61eb46f384031bde37f47028b8b0d8600046a88e27171e2e5413588a302be058c00f873d045e08c42a381c51616049c5b1871917262e34267801103d60ed40068a01011e238449e898709121ccc013401f8b72232c532401d9b5a366c3fa840a801b379c68c84031bde37f47028b8b0d8600045c78887172a2e340068d2f018e3254718812704d6133c451817d02fe04dc19882c906aa) (ReplayFast.packedGroup 6 0xdf42c3821108520b845cb405980b62e3402c87ac80cb10045ca84190b160df42a28703079a0f5423f8869173e13141db81bf0f55016602c858b1a65016e2c58b9100b62e545c68223140e223402c858b0e3a020202dc05b171a27b4446405b98762e445c6837d0b1627b4306826914c901665c88b8d06fa152411c858b197d007e791801e800f162c003401f92da2fd43a283ea800f2e3c5c98b87171a01645c889cd00022224003801f00da001c5c6805b061e22fc047405b80ca001c00f8b870002016402d80b107120e1c0f5406d940e018c2bf881b01ed016e5c68b91139a27d45b18b0f010e1c64134805b117e023a02dc269171a2e444448ab7064a1a9c4c581f1028a35545cb4059971a007c003855f06fa14e4032852d16c61fc2003cb8f170e0004032801f17160244050800709ae01645c94007972601945c588530e322e1c000801f012202845c68b9104f6001c5c3800101222e445c5806504f6100400f8b8d139a222418788bf1afe0ee42e68a65135e16e4312805b16b202ba003ce0f171a2adc5c8880d0ba2222424789cd147a018c200842909c20c2c2d8806d07160e241c38d550c4a00dc5cb8325097a152c58b85310ab602d458d8adf000e0c2c27084010bc20d3402d847902c216e205acab7016a0ad463140b597120ec403c82f10dc20b52036cb8d1722222455b87bb08e601b202cc13b17222e3455b827b00c602d440680b1008e0e242dc81dd1b2e016205acb9104f6017c2008b8d139a222418788bf1afe1c844d785cd02b601643128047015d02c65c68b9111122adc3dd82110a9601b6526806d0f8502be5c4887281432e445b187a111022e4a048cb8f003e000403280910a5a2d8c4fa8b8d12e209a40194091803e2e3c1858429173212cc0b2828106fa27840158434803f2e3c0008065171a007c5c589d115b61bf4047ca650c7a01c200fc15d0802007c0008065170e2b6c38c88530dca01e45c988530e32291c56d86fd13da2e3402789e3129a0a4422888ad094228dc5c88889139a16cc31886250eb2152c504401f971a01945b187f100ca00045c68b6302de2e444e8801e81171fa4599407b9722021c1c040779d5e2e340cb80ed042d01c613586ee80db2e345c889cd11122adc51e88df0b660c9c62e875880cb09ac03284cb02ca1c745c68001156e27b43558e0f171e0c3c532406584d633da031cb8d139a27dc4fc839d1afe247a015c3fd005501465c5839d192e1b7c22d404b85f20c0c390403f807e2daa000c00102b901265c5827b167e17442eb89c10da21b8c252403b870600ec674403f82d62992000c58b000100b612181c50181009e5c587a11716214c2744025867e0eb2011cfa91f2a2e540cf81c08037067c00d84d2801b1b444464001971e00040068b95082d007e1858032801b00340008b95004a2e1c5c78001001a009c5ca803f084201245c580230566281c3728b371726249400f8001095200fa00fcadb0ca61504235829f1142012c2e38259003e0a0c2748da90c1e191c12585cf0386264c303402583a60732011cb95000200fc6048a07004e2e2c3728b37171e0c2c00685550622049c246816504d61d242118adb005a02f40c4825b0c260914252802508d6295c3bc80a51c2a1d7c0dc8401186e038c65780c300f602e45da810705520424011837906ed01261858032807f00fc0138b8b171e0004006802909820122025cb8b0dca171c59b81d515c609141d98b490b821d942a088a10dfd01261858b950aaa2e3425b83db17f61c143a58ca5023e2e4c1de837b06fe0bac500829f114a30ca01fcb8f00020c2c006803388021a6a013c001004e107c5ca4027971e0004006802680570f541e9402180420a9c1d74027838a0c2c5ca8555024e123425c816504d61c8c3e68281035e00dc22b8c07075607e411684e305960e4403b83f109821c42006c00d004e2e540e989cf00020d8c5c784e108020e241c3817708f611f415b8308804f009c019802b17222e5401f8000804f012c5c58049000200345c88b95172600ac5c78b87006626ec20f854703a6333c3728b95083e0bec3828adb03a62e44490854704520e241c381771266009c32982cf053e23e431284990eca16cc5a488f3126a18a41b98d17023e16e2024c04b17161b940008b95001a107c015870515b62e4401981d31726151c1148ccf10a612643b28ae71716214c5c38671106e1b944dd8b950a8e390443d83b30b9e16e4024811f126a0dca025c2970002074c273403380022e54006841f0a8e2e4c1148b9103a614d4667802b171e2e1c2ec8389070e0fa40bb8adb0c0a012c5ca841f0616301c2ec84b71266287c19184e3006624c4132811f01f2338a025cb8d0bb62afc093804b083e0c2c2a381d3199e0e241c38177180e10042ec85350cc20a5c1a58e5f04de02dc07480e7043e016c248893080972e2c372804b120a2e2c372870110a62b9c24c80490ec9012e326865514a101261d888011042091201fcb87171a176c4dd88bf157e275a015c00100532e5420f838d041202bc25c81270a8e074c0b2826b11cd009e5c8893304ae0b3c14f84e4804303ec66c401f8dfe2a4c4508540801b00045ca8b8f082e000456d8905001a1e84135816511460daa006c00104122e5420f838d015e0b3c5008adb172623fc5c78b871716)))) (q (q (ReplayFast.packedGroup 6 0x2bec0af8bd7099601645c685dd17160a741478b8700ca01cc06d8b8d156e01cc105806280cb10644cf8557171e00ce01981dd010a019202ccb8d17162e1c47c805880f706d45c74073971a2adc1438885062a123c2e882f104e1018e5c6888513a6123a015c00b001a001c5c68b8715ea2bdc57e8aed0b1a2e540158ab706fa2e4c52585dd053e0a6c535859500c6175c5c781b5033a2b0a031cb95171a277c1d8888512d100ee0f9833c80172414721800d0b1a01cc5ca803b14960a7c1be85f9108a088c503800b170e018c0038b8b1726189c14d8adb1c821b942088cd70c8e0a4203bc3dd04ea0fe201dce43000e2e1c5c88635001a002c5ae8b5513522e344df80630b1a2e2c5c9862702960cdc59f803b15b602ec372841115a61d945738647150e28ec14887d70eea1b441c783450f72168a01dc159095d002e7218073172a2e3c006858d000e2e2c525829f0dca002c1be8223006617e4213830d108a2b4c052803a8017389c7578dfb058a001c5c587e500161054006858d14960a6c2018319014e37941b780630dca2b6c6d6829f1e8601cc7ca8fa91d8e2e3c7e68b8d170e2e4478189cd0d0a2e4c59f8e4115a6191c324841119d60a4447c8a7d0da22a5435185d103063c64420831500ee366c28081ff0a6d01ce721807306fa018c5c68ab7001a163400380bb1496177414d8d5f0e362e4c5c586e515b627b4720894d167e154c561826080e72e340038b87049e2e4a031c063015e2e52031c00d0b1a001c5c3852d171a093c5c9405b9716191c3f0838480b32e444e680ca80572e4431a807a801b00345c74023967e1b9442988f6803f152c1ae400d8046001c006802b0c722e4a006c05900462e34015800704762e1c419801f139a18d42c58b930296018c00684b9083e0594185834b039a28c43308081066e0b3c15f8a130dde114c13a8bed01fa016c44a8135020a0294651400d80c6162c5c9800d0a8a0df465f8238801b08ec0a58d6d0b162e1c7288833139a18d419b8401001a19a42c18135112a1adc0528a1119461c9c039861f0762018456d869716321c6436d882b0ec6215423a40738e72235c47287c90e3a01c2031c58b17262e1c1c58063083e0c2c0e6868f03520202031c23b1726052c48a85070da2223202ccb8d0056001c011823b170e20cc5c98b8d172a22245908b87139a18d455b814b057e27b445a81a5122a19e2011ce43003f001c015801f17162c4c0438b80803f2e2c0038b87003e1b240318b9500b2107c00f8b8b170e2e3401580070c6a1624011816509722e4c31384db082e09647208073082202ec5d480668047001c0318b9500b2008c5c9408182ca12e401a84ac80b3007c5c58b87000e1b242c58058801b052c208800c80b3007c5c688bf00c62e545c58b8700562734003863500b22e4c4878627132e27644ed8a4b0dca2b6c59f814b19ae10444ad800d0f920bf41a28ab1044620f45be88ea80b32e34003802b1716292c14f80a11725007e0318b9517162e1c5c6802b000e007c20f858706160164419823b0f1628d438c88530c2e19a45c98066803f162c00f40679716105c56d86d1013d01661858587172a2e2c5c38b8d139a001c31a8059000e2e545c9802280b306ac0b28417097212b456d80bb0dca00d41678059172604cc7208b3f08222b4c3238259196e01cc36840238b0e2e2c0d584171496390456d829f167e1b9456986470c92104470c8a050521007e5c58007170e02c4040800717162e1c7578dfb1a320b143f2800b171a00ac0588a231b360b1c18c806708362e4c099885f1f9a3d0c0318f95172a273471380bb1bca10041b78a4b053636b43fa8b3f02961b9456d8de90822335c03c8d2f140e1b4405286470126088c2e880eb0a6e3c0c0c08ec701f63ae40cb86851d9e143c087801f1e32008a058cb8d0056001c058823b0e322e1c5c98b8b04f60032058c00700562e4c5c58b8d149602ec050401f9e86106430e82231e323c0c35e8f0d1982007a057c40904d6132a050c29b167e052c3728adb19ae19246f48a051c31024e68c8403170e04e46dd8d3f1a7a3254346850e810320cc1244063971602040498587005602045c9890f171a22245c38007164217d45c58627049e024c0e68063039a0df41858b8d11122c844e689ad05720e7c55b852f03e6281c19e4093970e2e3401589cd000e18d445f8a3d01262e4c487824f0c4e018c4cb8cc906fa15142c585b312b2255c10886dc81272e3444488bf156e1ed43358c9e8103001c5c680910101018e5c6888916422e1c4e68635156e01640318735149a1ae42d98d7f12aa024c2e885a081230c2c2c38b871726093c200869a81032e340158b87000e162c5c9824f06fa1c0c1cf852f0bba1032036ca6310ad01665c68b870bae07dc0c0402b80b2161c0158cb100b20c2c5c8837d0b0e2e345c3840107a2001c41986c501022e3402c830b17220df42c3806c81032e540e6879717261c6453286bb1056213c42a8a01117e0b4c696865913b226c2036c9d114c9016e1468267173d00ae02c8b91000e00ac5c3830b0b0e2e2c01986c90a062e4c5c586c90f22189c0d08b95171602ec20b8e41082215f2015cb9300b22e440e68b9517160c2c1be8587000e2e345c381650066278401586c90c4e292c14e805b1c821044682405b8616) (q (ReplayFast.packedGroup 6 0xf5c1f0847b08ce03441ac8353119e01840d940bd9c82293c05f8411017a186a05dc54b172a02ec20c846708bd030e32380771722243c56d88f312f225dc4ae861b0e361c543688cd510e901fe0668b911726001c05b8b95099e2e3c06584270466047452586e71722243c56d8b870c6a001c14f829705362e2c59f862700ee335c32380db0a962c7c58c807f043a0dcc1678e41126a23cc20880c281b70a5c5c586e7167e335c3238adb170e2e4431a88eb16e22574079846906ae390420888f8818725dc30d40bf852e0a7c5c38b910c6a166c337866b0da21b945218411175202fc47c81c7076102de0668b91171e032c5c3863513da2c8402480db0dca0a1c5218b93121e189c03b85a3016e25dc4bd8c670822333406082f7119a2d5450d8c7b01861adc2da40db9c862e2a066cb8f000e162c17c80370026005c0f289f080cb2e445c780cb171e2e440438b8712e60192065c007170e26ec268858b1cb101965c880070b16390c17c8b8b049a29945c983870a4e01946c740c7934a1d72061cb9508ea0b7427c40c194520bda05fc6af074d02f65aa899714fe0a5205dcb210d3e169a039cb1d00e5002e64b800a81732e440a9816d08021dfc02740b7972204cc0248cba816b0c742f040b19f8a0eea057cfcd0745029e095896c81431c9422640238f16008a038c1c500e1027e64b839480e72d54039401f8b12007a049c853017502462c5812c810b1c64699407796ba01da00ac01503b5020e5ca809b099e062c1cd4081813631e421c407b8802393a03bcadf0e1101ce4e18ab5116101a65ca8419171e0be420084eb00be33f42f0831d062e0c6c65e805d0bd2203c0898465088a14d2033c90f135d019600382f90136203c0d08a65071227c2031cb8710662e4431a8b2105d2018c6a589b50d6d018e5c88b211a9101660e98b8f05f20a4c6bd8a4b0136057c147829d0b72158410883d70a7e0d646718869069a131c16c82d713e2020c3a9848b0376233a028c8c9172226ec66a86290991013e1038b908017002c1ce401f8852007a024cb9116422464598403d810e27d45878b6305a100de04d85b914c900ce0038b87139a069a015c72b0ff1007e17d87a4800f074c003400d908a0162005c6df0bc900260348b8c800f00340058b67171a002c003800d0b1a007c0158b6304462e4411d800917261a2422980fd076a0b7c1c381ea8057002400f800b001a001c5038419084a109c5c98b8f15b61b6c52a82c10d12114c61e8b8d0b1a00cc0158b9106fa0aec215403390321d92015cb93170e20cc31a814b17da00f415d834105d9007e5c68b95170e001c5c9824f0012002c006858d003e2e545c3824f140e25342c68b630a59007e5b18a368013002c0068b63171e00cc5c6800b000e00ac00f81cd17222e1c4e68635001a2e4c20f88330b1a0c2c2b78049001a1634005801f0056107c0e68b9103362e340038b930e320c2c5c389cd0c6a20cc40a812f07160e241c38009170e2e445c689cd0a760b3c01a80368093288c35b82df07160e241c3853b12c600da004cb870bae002433d81f50b5500ce00f802b039a2e3c5c5800b10a62e1c5c68007001a007c0158b93172209ec3c5823b083e163438c819b00cd00ae5c7801f001a002c5b38007171a02445ca401f971e007c005800d16c600ac019858d0446109c5b382ac80670034005801f171a2e5461e858d06fa1774707401f801600345c38007106616345c68b910c6a273411d8b93029635b40198a050da2281c5f681a30d6e007a019c02b001600345c980070066002c414800c80672e3c5c68b5716be2e445c389cd112a026411d8b67187a20cc2c68adb08022e1c5c88635139a1adc0198b87172218d44e686b7061e235c4d7853a80672a9c4728049006614ea024c401172216cc4e68ab111ca14ec49b89af1632077434a80a3194500ce1dc85a08057002c0038b8b0f1600345b18b87106616345c68819105200ac0198a0704462e4431a89cd0d6e2e4c00f8a6b0a8e24a2019c00b005600345b1858d0066088c20c8b8f171a2e2c0278b9280672e3c006800b103220a45c38b8d000e2e444e688330c6a1adc11d8b8b00660e2c5c98c7d181e14ec43e8050806700340058819105200ac5c38b8d000e16345b18b91139a225441986350d6e00cc2a58401013208ec5c5878b16ce17e41e385dd0a5e08444228307061a109c1cd83b5172629ac51d8911009227041d88939072a29e4144876f11bd007e5c885b3139a18d451d83b1003e282202ccadb0a3900ce5c889cd0c6a2e2c3c58033150e0ec413c824111d61f541c5823e80672e444e686350b360d746288b92805700ac5c68b95001a002c0038c3d0b1a2c845c8837d0bba383a015cb95001a002c0038b63170e16345c6802b140e2e4c127837d147100ae5c68b95001a002c4148c3d000e1634015837d0bba383a015cb95170e20cc5c88635139a1f0c44a827d0d6e17ea005c00d00161634658400b801600345b08af515fa16340038b8d170e00ac525829f05360a3c14e8a491af61c745eb815f0afa132c20c85dd1726016c02c80770a8a267c2ab807b00c605442eb8b8f0e0600cc1ea847f156e034443486631166131446782cf02f61182031cb93000e00340058afd0b1a2d84525829f15ea0a6c524805b076235ec38e857d0056) (ReplayFast.packedGroup 6 0x2b6c00881d3000227b40038b870b16024c0428ae7009e016410c4013802200041f68adb003627b40038b3716c2246c5878b7b12922a8438e80750109002e005800707b60ae45c7400b8b162e445c78401005a002c02f8b93002600740088001157227b41a48b5f005500765c7800b000e0082009c00b000e048400b400b8022000400d8b91005a27b45c38adb0e32214c5738a9d17262cfc13d801303c21e040ca800b0b420b9c012401397262e3c009801c805b2e3c003858b14ca0e241c38080802f001c5c7809102ba005c0168b67170e2e444dd801b002200044f6887713221c644298ccd118e291c5c9827b121e335404f85cd144e352a016c0110002005c00d8b9103a62e3c4f68007170e05746bd858b0e3a292c56d809311f22e4c487802d0022000400d8b91002e2e3c0ae86e51af61c740e9858b149623e40498b93121e27b456d8e4311b62cfc0038b87129202e402c8cb6805b10f402c80b90521005e003827f002d00ae5c3801b04f600440008ab912be078441b870f167e27b43728e41068e2fb4005859f0961005e008800113da005c55c801b171e00ac016870f17262e1c5c8895f106e2cfc20080070b1626bc1fa872700ae0e94052845111522b6c1d486d514b20e6441485d4805b162c01f402b971e005c56d8011000227b421780131725009636a81d0802f057400b40218276012a00bcb8f17260084009c58d15b6006c008800113da001c0e98037010a024c00980170102110441188da80432e3c5c9801d8022074c00d86e515b6100459f800113da001c2c5826b006e0f2c04280930026005c0af811b15422aa403c80810882135446d8189016a2f6200dc15d17160084008800100362b6c6e189d1171e27b40e5830f04721634047401b80222e2c0108001003a2d9c00d8b8f000e1c6456d843b13da269c003832f03960f6c121826b1969007600d8b8f000e00742c6807a803b006c0038011171e15245c58021000227b41a484d50059006e2c5802117262e44008800113da00cc4c888c916ce231c1f78b871376243c38c8b8b003615bc06080b10419006e0038011171e21845c586c3058a379c19f80ad1bfa100c54083331d620084000803316ce3b1c4a9802508860dbc5c88b9310be3c0c6d683ed1b361fd400d80a713da264446488c707de3e4c697801d110e1bdc6d785910ada00e40038011171e00840008b670e322b6c21d8b8b000e01c404d8e6b005500e67d480af0aee3c64791402b9716072c003855f0f2613f401540338b16001c5c782f91716072c047402d85f20f6c01640219716390a008cb87007200cc36480390e322e2c5c98033170e00e44198b670ce2077c0238b95000e162c5c7809101362e4431a89bb121e01ac31c86b70a8e004456d8049000e02445c8809b08022e1c1c485b9010600845b84049920214bc17e8049133a114c03f404985fa08842e5404780721c645c3803317262e3c023800701222e4431a89bb121e0302023c047000e02445c74047807200cc5c38671172620cc5c880490c6a0a144dd890f00d62c840f488eb01422abc5c38039106600cc03989ed16ce2e4c38c8ccd0fc635b444e40118022001a019c58b000e00cc1ed837d0e062e3a019cb930066001c2c58b91122e118c5c7403397262e1c01c8b91017609ec59f86e510a618e431a871915b6162c00380330cda030c368830f171e39640658a65017a018c1c4838717da390445082e500d21a944798a470eca0b042d9403397262e1c01c8b91017609ec37288530c6a1c6456d858b1066001c05f80cd171e0be40658a6500c602641c48387172a011c0198be500ba0ee403b813f02ea0bfc0638e3e806700e45c98719170e09ec372885315b62a743b281750da206646e285ef00661cb40c240778da201dc1ce40cd8d6e032c5c740bf97221c645c388330c2e2cfc372878b10a618e456d858b000e0c3c54a80cd01a62e3c72c80cb14ca02fc0318389070e01a425240d3970e20cc56d8719172218d4429861716be0c3c5ab827b0dca2a743b28195171e032c05e8895073a0b8c172838f11e50336573815c804331e414b81df0a962c840418b950592109c08c80208177001c5c782f9171602ea061cb870cda19a436882aa817f0c3c05d40a197222e1c5ca80a11642149205ec58b000e0ee401b40bb8b16077c04740b7800e0f6c72c8b8e816327b456d86e118fe287452a40af972a3e4c38680d304be02bc058839707e62da41fd40398072001c0488b8e81432e544f682548073162c01c407f9772339203bcb951c8210644508b3f000e133c4fe86a5059e121c2f4403983a600e403b8b931722243c5c3870515b6394c5258b8b053e0a6c47c86e5167e189c24c80a11a7626843854077971e162c00382f914ca0e1c1c4858b0102001a032cb87137619ac30082028073162c0e98a4b00fe03345c88b93000e02dc5ca84cf171e032c04d8adb170e18d414f829705362e2c3728b3f0c4e335c32380390a962c7c58c80c3059e02ec72084111b5216e465f4039852e2e2c5c986e5167e335c32380cd00ee2e1c313829b053e2e444878b8f01962b6c31a88eb0b3625dc4bd895b12ba02f45c88b93052e2e2c3728b87019a243c0328b8f01962dc401c829d051e0a7c03f80b7000e026c56d8b950832001c26782f9080216e465285f910a2))) (q (q (ReplayFast.packedGroup 6 0x845c58b93167e1b941be8b9107162b6c38c8c5715ce227c2d98d3b0762264c11e873a80432e542e5854715b61c6408f801d148e2d9c66a86f5012a16cc69d889b132621ac0f64011880200142c5849b17162e4c59f8baf0536113c00d829f06fa2e441c4838b070e09b45c688930042074c00840218042054c0118b8b17262cfc37289b91219008e5ca8adb0e32047c3b58b2702aa00a45ec8acb035900865c58b3f0dca2e442d98021172a1cec11e83b10a2e26e41788adb14a100860078b8b000a074c1368547023e007437a8095066e28ec0458032803716e45c78b9a802b2e1c0058b930002161c0e98021172200941c58023002a2e3c01585b915b600b400d8161153e2a6414f86e70eca29543ae8a61036e032c027402d95b6008c5c9800113da1ad2015cb8f000e026a011c00b0b0e008c0038b8f118900960128021002d0096005858700462a7c432832911f22e2a00bc00100162e3c405801713722e4c003801f06522e2c59f86e51219008e0058164802f053400b4021800e02445c7401d95c630a41cd401396722e4a000c0130001005e5c88b93121e2e1c4dd80130002054c0b6804e802b002c0b840058b1605741398b8f002e1c6400a801d07160df41c4838717262e4463c802d17161a243c5802115b62ecc0598a9d148e1b9459f802302961d940528061004a16cc22d8005113e220c015840101d61f7429d818f101e16e42d483e9139627142ec811d037a045447d80d70d7e2a945af86ea804300745c9815d002e00b43448b8b06fa2e441c580150e322e3c1398b8d07c6010404b8bb3148e1b9459f80230c8e16cc672889f12ca00844c986bf064223ca010cb8f171a0be401884cf15e20b3c20c827307c600741be8b910082025c1c5843301aa23cc2a586f3004210041f24031971e2e3400f827307c600741be8b910082025c00b802d17161e2c5c98719172a0a1c4b28b6707fe2b6c62c402d803a0e1c1c48273013900ae1868adb0766112c5bc402597222e5432b8a0a803b2e4c0ae8adb171e009438183d9003a2e4400a80170e3209cc31c802b00622e3c012802c80632e2c3448bb3153a291c3728023014a01843b28005173610044d980e301d617e4129807d0222032406285a9194e048c0de849f098a064a016c70304e6100472f829714ca057c01b402b971e009438183e3171a279c00e8b91002e2e544f6863b164200ac55b8889057a0b0c2d088c3007500965c9801d172200b44db801502ba005c38c890f007200745c8802d002e18e45b388bf004a2b6c13981df1cbe00c416f403997161a245d98a470c8e2e0a016cb8f048e2e32012c01716ce00745c78247005900865c680530091007600b8719171e0bcc5b3801d117e341456d8b950a8a00841858a8311960bf42974021971e0f7c652401d971e02445c64015802e2e3c139829f10a62e2c5cd84011cbe057c5c985b9004a2e4400a890f135e00dc3814015971e005c5cd8853171609cc72f815f0af62e342dc899b0e32205c1a1881903be2e4c012801d15b632245c880310d1e21543e48ab1109e2aec41381fd01fa13fc4808401179e025400a81dd078e224c1508147004100de01f81dc804b02244e3401d972a383c5c6401783a6394c5c58037002e2e3c1398a211782097426585f901262114023815d1726005c01b8e5314422f044098163004a09cc26580390bf221145c5809304ba0a2c5c78401051e2b6c00e86e5148e01e43b28cd7014a03ac07787cb009603d42fc821101a2152c26283610ad60082025c291140e0b7a023c703080229940ee8adb0dca01e466b80a515fe234a012cb8b01260f140124039971e091c5c6403783a62e541398a210de2132c01b899b1c1d00de5c78247171900961118a0715b60074148401797262e3c1398039008e00947298b8b0f2200dc00b804b0b2a058c5c68093101e17dc5418529124d00967298024808f09cc01c8b9302ba394c5c587911672016c0128047172a09340288a070a5210645108093186501460e982730072012c5c68791171e080404985dd039d012e1238b8e808f2e3c10081a10e060f8c0238b8c804b2e2c5c98b8f17220bcc5b081a1172a081401287ad14422a0c2ba4049971a0f8c02082f90261011e14382c2807f078c05182da807314ac26540378f221f7c1df859516720a7c1c284011c4900d656d80788067191c3e8402180422e42016cb8d117e2e540c6871b1a0900962c48024805727b4036402583a61bc2010c9b701b100765c58b3f0dca191c02d8cd70449005e0e982588027004c0058017170e1b2448240138016163c05b8b8f0025006e135816504c5005e5c5800b0651004e5c98b910016162400382fb0802019c04d8165097e032c5c3880b06e200dc1c4838710ce07943bb8a3113c2138c01a8ce309ea2dc45ca85a7023a03e2008c085148d002e005800705f22e3a005c00b000e02445c7400b8016005c1df8007002600740908b870ce22d9c5c889bb0036004400089ed15721c3c41b81e111c616042bc8bef081e335402888c715b2080c314806519320dd42cd884d0b4900765c3867116ce0efc00d8011000227b456d83ed0dca264443b871910a633344638aaf15ce2a743b2887b037a20bc3c387890be60662009c15d03a62e1c0058b911376005c1df826b00262e4c487801b167e) (ReplayFast.packedGroup 5 0x465c68247171d001600281d304da00a409387b0801f000c2c5800503a6003420f82df04da153c25c8b0b1722042c0438c4310162e3a006c009000a151c00181d30b1632fc007858b00060044001800d02b900465c68247171d003e22784bb0b8a0a7c5108adb001e162c0018247171d003e5c685dd111a383c55384d50c8a31e40938163084a11746748af308ce2bf42be400d8a8e162c0e98cbf17161fcc510888d1a4e10242fc88230019002600181d30b16126c2e181c90012000c2c58247171d00265c68009000600142c581c90936151c0e9826d145605e42188313171e249c11b876080131fcc674816280070e1c1c48c7917260e240e9858b175e113c24d8b8b00360ee400780110362045c010800307c61c6400488d9172a2e3c2008e5916ce00640098095011a1d4c4818adb18b233543cf83fe80332e3c07080ef0a35004e1f1826d0082037a004c00904da006c00881d30712003c0d8800307c6045c5c78599044e0102004c6e70022162c5d7844f0e32008414f8b8f0802004a001c003171a00841c4801b001e00440d8858b000a2ebc24d8b8b053a0a3c14f844f17260df45c8838b03a609b45c784011442224c00c803d11122adc0f7801d0056152c2a18bab0e7200945c88b8f0772199c01180b3001100961a888ad06ce038401288b68057162c002844f175e0a3c0088021171a2e3c0e98a210712006c00781b104da0a7c001840100322adc5c9837d1722126c5c5803d03de007408b802b0b16126c5c581d3175e0a7c14d8a2100c22a72015c8ad0152199c2d4804d01d50096021867701b9008e0218677019d007656d84e10d9e355c62a83e710d100665c78117172a151c0b4811f11b2120c1d786e708b202ac009c0350bc1000e5c6802103a6006c1c4800f002206c408b858b175e0a74147837d172209b400c800303de2e3c20080550bc20db41b28369173e150c1f38277079623ec565888b04360b3c2a84003800a162c24d8b8b089e1e8428c801301e2000c01080110036003c5d7829b053e2e4c1be8b9107120e2c1c381d304da2e3c2008055144200f444985e1172a0114017811f003a2b540c8809519021b6451d402183a6006c008858b089e0e2400781b1171e232c56d86fd172a273c23e88d88023006c007858b000a2ebc14d849b053a113c1c481d300220c3c5c7830b11960be45c68adb1b862e542e58547023e236451686f50206158c037856902860502008cb8f000a162c24d8b8b17262cfc5d7829b089e02cc372801b001e0ee414f837d17220e241c5838703a609b400889650042113c0a7815300461e6c38c88a480472e544dc890c8043)) (q (ReplayFast.packedGroup 3 0xc00a8001172600140a481d30016001c180858b02ba0ca42738803171e2e2c059829f15b61004065801f167e1b9438b800d13da0a42004c003001624140ae8009000600540008b93000a05240e9800b0b160ca4273801715b62e2c059829f0d610026001800701222e3a002c003000e2e440488b8e800700240e9858b144200145ca8003001e1774707400f8b16000c5c68247171d00361258b8b00ce191c321400980120c2c5c74009800a2e544c6858b0c8200245c6800313a20f1a004c0030b16091c5c74005801a1904001858b0022000c2c581d3001a107c16f80090676003c57780050e022e3c20b8adb004d) (ReplayFast.packedGroup 0 0x906fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000080000084000000820200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000080000084000000820200084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000080000084000000820200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 53, 59, 86, 91, 115, 158, 175, 206, 231, 235] 0x88000004000000080004000000000080000084000000820200084000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
