import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe3dc024e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x149e8c288)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a27446885) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xfa5ed25c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x2b5)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x129e4c496)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422744681d) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xefdd8256)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x165ec4298)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d633270)) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x106605262)) (leaf 0x1ca35462845)) (.fork (leaf 0x1fa2043e85d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x16a2b452885) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 21 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(start h 2 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xe95cb252)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1546a128e)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x13683c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12fe5827a)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e891) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf4de23c2)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x153876)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x124641274)) (leaf 0x1c236468861)) (.fork (leaf 0x13a26c4988b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1338b6)) (leaf 0x1b635c69853)) (.fork (leaf 0x14621441803) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13ee764ea)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1d62b45588b) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 19 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe6dc6250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xea15429845) (leaf 0x14fe9828c)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x113e2026a)) (leaf 0x1c236464859)) (.fork (leaf 0x1a625c4a893) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xfc5f13e0)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1b43584d) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x12ce524a2)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1706d929e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x120e3a272)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1b22644b895) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x10960b414)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x140850)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2dc53887) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xecdd2254)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1378be)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1035ff260)) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43d85d) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13e84c)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c62ac538a3) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xf7de825a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15687c)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13b8c6)) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c4688b) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1438d6)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe55c3250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x14ce9228a)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1358ba)) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744680d) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x2bd)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x12be50278)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xf0dda3b2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14e8ec)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11ee36270)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x16e2644b817) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x108609264)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x136e6627e)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a29442825) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(start h 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 25 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xeb5cf252)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1576a754c)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x117e2826c)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16a2744a893) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1015fb260)) (leaf 0x1822c450841)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1c230450899) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x12d8aa)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x181efc2a8)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x125e44274)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1762744d81b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x10ce12266)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x141e7c284)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b4558a5) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 47 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 23 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe7dc838e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1478de)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x114e2226a)) (leaf 0x1f236464859)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xfddf425e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12de544a6)) (leaf 0x1f23c474869)) (.fork (leaf 0x1c22844f89d) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf3de03be)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1776e72a2)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122e3e272)) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22844c819) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x10a60d418)) (leaf 0x1e238468891)) (.fork (leaf 0x1021f430841) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13b66f280)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2ac5188b) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 22 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 56 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xee5d5254)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14b8e6)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11b62f26e)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1aa2744a885) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x104e02262)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1722dc4c897))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x133e6027c)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xf8dea25a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x18c7112ae)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x128e4a492)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a26c4681d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x134838)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xa213424811) (leaf 0x144858)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x128820)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1458da)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x111e1c268)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2344280d) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfadee3da)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x2b9)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x13c848)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf05d93b0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x14d8ea)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11de34466)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16e2644b887) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x107607262)) (leaf 0x1a23346288d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1f23dc5c8b7))) (.fork (.fork (.fork (leaf 0xd216428849) (leaf 0x13f84e)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 21 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(start h 4 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 52] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xea5cd252)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x148860)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x116e2626c)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2644a893) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x130830)) (leaf 0x1822fc58841)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13065927a)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844e821) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xf5de4258)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x17e6f52a6)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x124e42482)) (leaf 0x1c234450861)) (.fork (leaf 0x13a26c4981b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10c611266)) (leaf 0x1b634c49853)) (.fork (leaf 0x3105209411821441004) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x142854)) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1762ac5182b) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 36 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xe75c738c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x150e9a28c)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x11462126a)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x12f82e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12d6534a4)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xf35df258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x173ee02a0)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x121e3c272)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1b22844c895) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x109e0c416)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021fc3e841) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a66d280)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 45 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xed5d3254)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a62d26e)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x131832)) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13365f27c)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1c62cc558a3) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf85e925a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x188f0a2ac)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x128649490)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13a26c4a88d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x10e615266)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19626c4788b) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x145e84286)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xe5dc4386)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x14685c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11361f26a)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1622844888f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xfbdf03de)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x63e)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x12c6514a0)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf15db3b4)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14f86e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11fe38270)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x16e25c43817) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x108e0a412)) (leaf 0x1e2384688cf)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x137e6827e)) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e29c51887) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(finish h)⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a8a4)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xc216424819) (leaf 0x157ea854e)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x118e2a26c)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a885) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1025fd260)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d875) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13165b27a)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf75e725a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1558fa)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x126e46274)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x17626c4981b) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x10d613266)) (leaf 0x1ba35469895)) (.fork (leaf 0x14e25c47887) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x142e7e284)) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x15a2ac5288d) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 47 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1298a2)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x153ea028e)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11562326a)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a62cc4d893) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfedf625e)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x13d8ca)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844e899) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xf45e13c0)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1528f4)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a844)) (leaf 0x1c237468861)) (.fork (leaf 0x13e2744d893) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10ae0e41a)) (leaf 0x1b635469853)) (.fork (leaf 0x14622c42883) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13be704de)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 19 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12b826)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x14c868)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11c63126e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x105603404)) (leaf 0x19a31442845)) (.fork (leaf 0x1fa2043e875) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x13466127c)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x15a29451885) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xf95eb3d4)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x18ff182b0)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12964b494)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1422744a81d) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10fe18268)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x148e8a288)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 20 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 34 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe45c124e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x14585a)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11161b268)) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b446885) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xfadee25c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x2b7)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14d86a)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11de34270)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x106e06262)) (leaf 0x1ca31442845)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0xd216424847) (leaf 0x134e624c2)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(start h 3 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 52] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xe9dcc252)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1546a1540)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x11662526c)) (leaf 0x1f636c698cb)) (.fork (leaf 0x13a2644a893) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1005f925e)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12fe584ae)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c23045089d) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xf55e3258)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1538f6)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x124e42274)) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x10be10266)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3105209411822042804) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13f6774ec)) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1d62b45582b) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 29 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 26 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe75c7250)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x15069928c)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x113e2043e)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a626c4a893) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xfcdf225c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43284d) (leaf 0x10218420821))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12d653278)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x12c8a8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x150870)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12163b272)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b819) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x109e0c264)) (leaf 0x1e234466851)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1408d0)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xecdd23a2)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14a8e4)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x119e2c26e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2644a885) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x103e00260)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e8cc)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1c62cc538a3) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf7de83ce)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1568fc)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x128649276)) (leaf 0x1d639471863)) (.fork (leaf 0x1422744d88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10de14426)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x145683286)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 20 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe5dc4250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x14d69328a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x112e1e26a)) (leaf 0x1f23646a899)) (.fork (leaf 0x1422444788d) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xfbdf025c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x2bf)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x12c651278)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744681d) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xf15db256)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x16ced229c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11f637270)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x16e25c49817) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13766727e)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452885) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(start h 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12a824)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xb215424819) (leaf 0x157ea8290)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11862926c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a25449885) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x101dfc260)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf6de625a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x15587a)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x126645274)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1b62744d81b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ce12422)) (leaf 0x1ba354698c5)) (.fork (leaf 0x14e23c44887) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14267d284)) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45588d) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 23 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 20 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x129822)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x114e22442)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a626c49883) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfe5f525e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xfe1dc33837) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13d84a)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c22844f899) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf45e1258)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x152874)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12363f272)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x10ae0e264)) (leaf 0x1e238468851)) (.fork (leaf 0x14621c42883) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13be70280)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xeedd63aa)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1626bd296)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x11be3026e)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x13a25442815) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x105603262)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021f43a85d) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x133e604be)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf8dea3d2)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x158900)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12964b276)) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744a88d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f617268)) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x1448d8)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 20 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1288a0)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x14c69128a)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x13583a)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x2bb)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x13c8c8)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1696cb29a)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11e635270)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x132834)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13f8ce)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b452885) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xeadce252)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1576a7290)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11762726c)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a25449885) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1308b0)) (leaf 0x1822fc50841)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1306594b0)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c22844c891) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12d82a)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x154878)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x125643274)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x10c611420)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1428d4)) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe7dc8250)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14785e)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114621440)) (leaf 0x1f236464899)) (.fork (leaf 0x1a626c4b893) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x12f8ae)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfa1d432835) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12de54278)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14227c4b88f) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x151872)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12263d272)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1422644a819) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10a60d264)) (leaf 0x1e234464851)) (.fork (leaf 0x1021fc30841) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1762b4558a3) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xeddd4254)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11ae2e26e)) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2744a885) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1318b2)) (leaf 0x19231442845)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x13365f4bc)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1c62ac51883) (leaf 0xd8daa352))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf85e93d0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x15787e)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x128e4a276)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2744d88d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e615428)) (leaf 0x1b235c69897)) (.fork (leaf 0x15a23445885) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x146685286)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 20 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xe65c5250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xba15429815) (leaf 0x1468dc)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11361f43c)) (leaf 0x1c236464899)) (.fork (leaf 0x1a22844888f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xfc5f125c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x12ce52278)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf1ddc3b6)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14f8ee)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x139842)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10960b264)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13866927e)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e29c51827) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xec5d1254)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13783e)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x102dfe260)) (leaf 0x19a32462885)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1c629451883) (leaf 0xd7da834e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xf75e73cc)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1857032aa)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x13b846)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x10d613424)) (leaf 0x1ea35469895)) (.fork (leaf 0x13222443885) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x143856)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1622b45288d) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 20 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xe8dca252)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x153ea053e)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x115623444)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xff5f725e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12f65727a)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xf4de2258)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x17aeee2a4)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13a8c4)) (leaf 0x1c2364688a1)) (.fork (leaf 0x17627c4e89b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x133836)) (leaf 0x1aa34c49853)) (.fork (leaf 0x12621441803) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x13e6754e8)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762b45582b) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 46 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14c8e8)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1388c0)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a885) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x105e04262)) (leaf 0x1ca35462885)) (.fork (leaf 0x1fa2043e86d) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x16a29451885) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12e82c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x2b3)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x129e4c276)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x110619268)) (leaf 0x1c23646b899)) (.fork (leaf 0x15a27446885) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x14968b288)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(start h 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e5eb8bdb0ea12f5e5f78bd70e7d2fbe39b873917d32fa4184863a97d3011c182863897cb2f9c5f2882897cf206c5db881c97cb2f945f18bdf102e20145f68be70f721e843d1878f0f06020c3bc4be797ba2f945eb8bdb175a2f7c54c881717da20644008beb0fda1f4c5f3873f0ea22fa43b087710f092fb640388050d1a1ea25f5c807100a1f6c34887dc97d32f5c5ed8bad1532201c40287d30faa1f043e187b50f3e2f9c39f87510ec21dc43c087790ef602bc1b8863a97cf1f0c3e08807100a1cdc39c80b106e618ea5f2cbdd17ca200a5eec7f5175e1fda5f2cbe517be2f8c3f887f30fb61f745ee87830f462a443e98be18f821a3c3e14a9195221ee25eec7dd0fb61de4344877a97c72f7c5f1878897bf2f7c54c877297bf2f7c5d6876297bf2f6c5ef875297cb2f5c5f24bdb97ae2f6c3a04bd797ae2eac3964bd797ae2f645e987170e321c3c38887010dda1b9c33386e897cb2f945ed8bdf17c62a645d687d915221ee43eb87c30f821d043a987630ee61e243d187830f0a1de43bd87710ec21d4439f87370e7202cc1ba863a95232f8c5eb8bab17b62f7c5d68a99163e2a445ea87870e2e1e8439687bb0e821e743a987830ec61dca5f1cbe315321dd25f1cbe3175a1d925f1cbdf17c61d525efcbdb17be1d125edcbdb17561cba5edcbd717b61c725ebcbd917ae1c0a5ecc6fb17521bf25eacbd50f512f965f28a99175a2f8c5ef8bab17b61ef43df87a9163e1e8454887870eea1d943aa87450e5e1c6c5eac70f0ce21c42548c7a90ef21a1c3bd4b1f8f521e3c345879097cb2f945ef8be315322eb45d58bd70f4a1e9c3c78791163e1cbc3a287550eca1dd43c387890ef21dcc3b187530e821cb454887030e2e02143874a918df62a4437e4b1f97b62f5c38d871d0e221c0c58f86fc97cb2f9454c8bad17c62f7c5d58bdb17ae2f4c3c5878d0ef21dd43b287550e861d1439b872f0e361c74387870500221b9c3764bdf97562f7c3984bab8e4a2eac3934be595322f943bb4a998ed22ed43b54be5975a2f943b34bad8eb22eb43ad4be597c62f943ab4be397c62f7c3a387490e6e1cc43928a990e4d2f965f28be30e952f965f28bd50e692f965f28bd90e452f965f28bdd0e192f965f28be10df12f965458a890dc92f8e5ea8bdf0e652f565ec8bd50e412f665ee8bd90e152f765f08bdd0ded2f865448a870dc52f7e5ea8bdb0e3d2f565ec8bd50e112f665ee8bd90de92f765438a850dc12f6e5ea8bd70e0d2f565ec8bd50de52f665428a830dbd2f5e5ea8bd30de12f565418a810db92f4e5408a7f0db52f4652c864b14ad2f165e2895a979f2f144ac4bcd978a255a5e5cbc512a92f265e28952978f25445e2c643129d2f0e00486ab00152f0600486a900152efe00486a700152ef600286a5000d2eee00286a3000d2ee600286a1000d2ede004869500152ed60028683000d2ece000867f00052ec6000867d00052ebe000867b00052eb6000867900052eae000867500052ea6000866d00052e9e32686450cb92e9632586430cb52e8e322864d0cb12e86321864b0cad2e7e2d1800a973b16840054b9b8b3e002a5ccc59d00152e5e2cd800a972b16340054b938b16002a5c8c58900152e3e2c3800a971b16140054b8b8b02002a5c4c57f00152e1e2be800a970b002c2bd80089707002c2bc80089703002c2bb800896ff002c2ba800896fb002c2b9800896f7002c2b8800896f314940034b778a46001a5bac521000d2dce28f800696e314740034b6f8a36001a5b6c4fb000d2dae27c800696d313dc0034b6789ea001a5b2c4f3000d2d8e277800696c313b40034b5f89d6001a5aec4e9000d2d6e273800696b3001c272800496af001c271800496ab001c270800496a7001c26f800496a3001c26e8004969f0edc0054b4d876a002a5a5c3b300152d261d8800a968f0ebc0054b45875a002a5a1c3ab00152d061cb8002967f0c7c0034b3d863a001a59dc31b000d2ce618c8006966f0c5c0034b35862a001a599c313000d2cc61888006965f0c3c0014b2d861a000a595c30b00052ca617a8002964f0bcc0014b2585e2000a591c2ed00052c861758002963f0ba40014b1d851e002258dc28d00112c661458008962f0a240044b15850e0022589c28500112c4613e8008961f09ec0044b0d84f20022585c27700112c2613a8008960f09cc0044b0584de0022581c26d00112c06135800895ff0024134800a95fb0024133800a95f709040024af9847e001257bc23d00092bd611d800495e708e40024af1846e0012577c23500092bb6119800495d708c40024ae984460012573c22100092b9610f800495c708740024ae18436001256fc21900092b7610b800495b7084c0024ad98422001256bc20f00092b56106800495a7082c0024ad1800a08240034acf800a081c0034acd800a08140034acb800a080c0034ac9800a08040034ac783e20002562c1ef00012b0e0f68000958304740004abf81c6002255ec0e100112aee06f8008957303740044ab781b6002255ac0d900112ace06b8008956303540044aaf81a60022556c0d100112aae0298004955301440024aa7809e0012552c04d00092a8e0258004954301240024a9f807a000254ec03b00012a6e01c8000953300dc0004a97806a000254ac03300012a4e01080009523007c0004a8f803a) (q (ReplayFast.packedGroup 6 0x3ec0798ba49b1f0fd41f88b9918d5355e16386509a87350c04a86811aad36360928133088d362e0be84930c81362624b863e9b0f11dc1ee846d0c6636162e88ba69b0701cc02b809c9b0319442ff8c689aff193c2e985f69afb2fcc2204d7b8bee193a6bcc0a919822e826bbc56b16ca159a54bc64903c22a5c0f54d7581ee03e43294d738c7e35040ad807901ee194a6b8c32b1adf104c2204d6d8c7602e434280ba9ad718e417386ad05c935a631f813302b5359e68d85bc9acb134426d8d6383c219226b0c639002e32ec55c8d5f96222e926aec5bf0d9a16f26adc3950c75356602b8d5780d22e826aac6010c1a194415586409aa7078c3244d518bea193a6a7c5d70c9d2bae05f863a9a9719246a584d50c8e068c0f08aeb03cd35365bc8ba29a97135c0fd86469a93193c28c8d269a8f17bc3274d4589a619226a1c0970cc6026a6a0c1590c7d2a8e31f8aa31542056269fc409081e34f60b286409a772fa467c4d3984b6093412a85671a6f13443244d35880612aa699c5d5092a18ca698c24d058534be2e6864e9a5b19240fb8d2b83460782694c63b07261abc1c84d278c9e165c2f74d25816e18ea5cdc6491736132a691c06300aa2e82690c63f0812126c22b4d1f838e191a68ec63b07261ad41ca4d1b8b52169c5d34d198ace15a429985491745345e0ab863e9a2b18ec6668ba306c60e4a689c2f905fa1952688c30707e1343e1d283a3032d34365f98067088d342e31c8301095e0b8a684c65105aa0a8c683c2cb0d3e0b22682cbf302820f142234d0385aa34060b6819699ff166467d4cfd82f605b466784090c8133ee086863c99f3100c1f84cf787ba0fca66bc651048e335a67ac64f0b8a17ba679c51919e308bc3234cef82aa18fa659ccb30c79300e601864e99db18e433580150c71339667289f299d733944fa4ce999ca27da5e0cbc11475339e31d852b06ce0e42672c9ef177627c25e0ca37178228e2671c65105520b22670cccd1746337e2068446992f0f7464b4cdd82ea18fc0ba816d02f6190420484549947328c5034cdb9946282266ccca31415335e15082c699ab18ec6668ba306c60e3a669c3a5073e0272668cbbf04e1333e2438640999b0ca419e8ba29997057431f4cc98a8a150c32882570c91331e26d84d5198b073c3234caf995e18f2661c10f0c7933061b480ad0c8132fe2e285cd197b0b0c3284cbb839a191a65cc1cb0c8d32de1158227174132d61168646996716640874cb198a617bc5c78591174d32be0918114995b08a41128ba0980f301c3274cab85921942654c5c50b9a329e1628650994b14a42988ba29947280c5de8a04994303340c94c9f8be6193a64ec52d0a7a2e8a64dc63d01ce03cc6054c9988d2110a64bc3d7174d32562048444992710242224c918a2617ca644cbbf1911320e3168b730c6531ee0b6816b02de31e463d8c8296172c2c5d24c898976160a63dc5c50c7e17542f985f509fa31ec5c4863f081a322422a4c8f805e042a641cc7902de05ac0b68c8298f7141c63d4c89966211225b6cb6d1745320e2e2863f0baa17cc2fa8c830c66322431e8b8d0c7e048c2d38c6b174e0fe4646c40b1692115a644c63f0baa18cc644863c9917151c5d14c898d9e191c01786cf0c8e0a0c5c6863f0baa043464385a7174d321e31f840b079e115a641c63f0baa17142f985f50d9e191c2fe85fb190608bc31e8283005e321c0bf80c7021618ec1e2850709fa2e8c20683290891321e2e2809517e6163c6358ba708161122642cbf3078a050421f4c838c7e142c2818c81974610341a0845498ff018431d4c7d8696115263dcba30a8e17f43184c7988be05ac31f4c7787b20f845d34c758a8e14ac2b64c7385460b22638c2570a720b0a637c24d049618ec636c3070c9131ae1e183bb174d31a632885c50c31319e01480670129319630c865098c71454289850d012a3186017864698bf2f045d24c5d8b52316e2c785be98b30f6c1dd83f898af0ccc21f4c558c7e03ec0ad4c538be6193a628ca7d15192fc65f889ce989f2fc44e64c4d97e2272a625cbf113912a4654888a298932a444504c479522227a622ca911139310e548889a98832a4444c4be597ca20ea5f3cbe7104d30fe5f38824987b2f9c4114c3b97ce208261ccbe7103d2f765ee8800986f2f743ff4c3597ba1ff2619cbdd0ff530c65ee87f897c72f8c3f74c2f97c61fb25efcbdf0fa130b65ef87ce97b72f6c3cd4c2b97b61e625facbf50efd30a65fa877c95332a643b74c2795321db25d6cbad0ebd30965d6875c97af2f5c3a74bef97de1cf2611cbef0e752eae5d5872a98432eac3944bd997b21c0260fcbd90dfd2f4e5e986ee983b2f4c3764c1b94fe1b6260ccb610a4e2e8a60bc5670ad22d843698ba2982b006c31c4c1388121054608c15b0c7d303e0ba816d0c7e19042048442981b05ac0ad4c0b822a18f2604c64f08d2301e2e285ee980b193c2328c038baa17c2600c1d503d52ffe32381a303ee071a5fec64709a2136c3248bfb8346071a5fcc6510a7218525fbc4d10b712fc64e28bb3138d2a4644a8bb1112d2f8e5ef87d517c62a425efcbdb17be2fc25f1cbdf17c61e8a5edcbf517b61e025efcbdb17be1e125fac7790ef62fce032863b067601ac31c4bf18f3e1ed43db8b1f0f312f6e5ed8a990ee12f6e5ed8bad0ec1) (ReplayFast.packedGroup 6 0x37cc5e88dd49bef37dc6fc8bc1145e37ea72dce5b1cad397672e8e589bfb37f46ff4e5b9cb6336272ece5d19b537f66fe8ca29cb7396c5004e5d9cba27fa6fecdfd13f9396e72d8ce89cbb39746754dfd9bfa339272dc9e31cb539764f08e5c9bfb277c6fe4bc792822f1a731ce631ca539967328e5e9ccf399c7304e799cf239d273dce7b1c0139ce739890b1ced39f64718e7c95232a4472a4c49989239ba623cc471ce131166228e829887310c7424e039c0622046204c39901230e2618c7df18612f5e5eb8bf4984b30946144bd797ae2a62612cc25184d2f5e5eb8bac984b30943a68c230e26308260fcc1f18361baa710ce210c75361e1eb8d869c970f1c7254d1998ea3462658ccb10c9d37761838ddc9b5b0c1c6d64e41865e390270ec16d1c3934c66988650992332443274bfd89aa2ff2676cced18292ece5d981f29ddb05a43204eeb82c61902774c48b0c812ec65d883fe9dcf120c3204ee5890a1902771c1c90c8d3b861c9863a9dbf005c31c4edd822618f276dc1110c793b66085863c9daf114431f4ed58be2193a769c5f70c9d3b4624486409d9f113c31f4ecd88b218fa765c4570c7d3b26229863e9d8f0e3c31d4ec58c2a1942761cbc30b493b065db83b89d7f2ed41904baf975e030a75ecbbf0b053aee17286389d7317bc3274eb78596194275ac3910c753ace1c6863a9d630b9c31c4eaf817618ea756c0bd0c753aae0f286489d532ee410a4ea783d61922752c1e90c913a8e00c86389d43004c31c4e1b9732386a74fc63b0a723a761d183929d3704a420c863e9d3318ec12a8d6c9d2f193c2e485911aa13a5626386489d27019c01580949d23193c2e885f09d1f19442e286149d1b01cc03d8ba09d172ee42784e8982d617fc3204e878b5616b432a4e1b9726386a711c38d1ab62d6c5b88e2297b32f6438a4e039c0622a2742ce0311553a0e70188ac9d0323e447e4e7f91f223fa73ec8f911f539ee49089249cf324844934e779242248a700ce01126939d670089369ce738044994dfd9bfa27a26ffcdff142139c670188ae9cdf380c4584e6d91f22402735c8f9120539a647c89049ccf24844944e65924224aa731c9211259398670089389cbf380449d4e5d9bfa27aa72dcdfd13d939666ff8a129caf37fc50a4dfb9bf628d26fccdf9148137de6fb8a469cab380c4594e539c0224f26facdf514dd2f9e5f388389bab375452f4df39be629925f2cbe510a139461f183db174d393e07280eb17493936327851308ca17ca725c4b50b05392616e82db0ca9391e6cc81649c8b18f404e814b0229390e31d8249014a02f2720cbf3066e025471fc0290c712d965b28b670c6138f61e583bf174d38ee02f80949c73101c2dc4e378baa354271ac445166a10fa719c467032538c606383c10c7218f4016805f012938be1f883f51686385a6dbc1ff0b7236dc2c78d8e9b5b18ec5f483031b5938b607486389c57150430e4e299a520e4431c8be91c11389e5f482ff1c1218e2712c06d17413036606863e9c472cf45d14e218ad60e341c88b751999387e0b581989c3b05ac0b7863f0baa18c270dcb49174d38661b38cce9c2f2e645d34e15966a333a709cb371672333a708c0c700c20252707c4d10c9201147044e0d8812111a705caa7174138262688d651c0f068c3244e0586c60d9c5d14d2d97d20bfc1838d2d0c7130be0bb84a30c7d2f8e0e881d70ca5307622386c308812f4e22f8447087e102c2e48d1a97db18e4009865f002d2f761eb83f897570e8c1d2819297df029c5d04beb845a02525eacbd50f612f965f28be797ce2fac5ed8bf515322eb45eb8bef17562f6438a870f17ba204c4028c2b01121e3a5f5cbeb17be2f744098bed0f612fae5ee8815186e204c5f587e897ab2f5458f8c2b0f652f565ea8bd90e2a2eac5f78bd7175a2a645fa8b1f0f292f665ec8bd318361b5c36a8c1d0dce19843744bdd97ba2f8c61687c30f8230bc3ed868f0fb9380e4538407114938067008641126205bc4974e01926212744974dfd93ca2ee44f34dff9bfe19246fe86510a6a283a6fecdfd0c76283412d8a0e9bff37f431d8a0f04b228326feca0f199228326fdca31177e28ca6fcca3f1b7e28f26fbca43178629126faca6d1aaa29aa6f9ca611a9e298a6f8cdc70c8137be2cb85c09bdb2574258895e9bd717142f94de98052042a6f3c07700f2194a6dcc5d5193d2b3e5688acf159636e26f2c05700d236826f1cd9119f5378622a863e9bbf19041b68413199d377631d8be9060634946edc05f0c7137665de8ba29baf103c099863e9bab296c6978a5c9b2710246c94dd382ce19026e4c0611b9137460de86529b9f03d407f8ba49a8b07f46a24ba9975219526e6cdbf0b7d372e1168dc9805e02526e3c16d02d605bc31f8dc58baa18ca6e1c61b0ca137062ef86329b7f16643274dbd97562fba6ddc95d097a257a6dcc63b1b322e8402d80bc9b6f16f40ff8d5d0c8d36d61a08347174536ce2e98c9e9b6318bc36386349b5f13243244dad9a4a362603786389b17362c6c44dab8c2e19426d4c4d50acd369e32481e50cd607aa6d2c1250c7d368e20384030331368612e82611741367e31f84570d72113a6cec0cd195b360c6568d9b9a8601ec04b4d99814202945d04d978c9e144c2eb85f29b2b13442de4d938c7e123c22d84569b23))) (q (ReplayFast.packedGroup 6 0x2f8c7bb86991aa53e2620d8ee89f0f333c7728b4d1e313dee1b18f7b1c093e167bd8ba29f0720fc6e7883c96db2dd45b64f81942e286412f826317413dfe0178f131db13df61e78ba69d2b12bc74a4f7386520cf47b98ccc9ef7322c2e986309ef3193c2808d7e9eef19247558d63033e2f8a5b2cb651afd3dd627e85071c093dce27e8f4697c701e403b8be31d192c3e5878ba49ee3193c2e98b65193d3dbe31d8ba31c0a0c9c6ad4f6d81363da46a486469ed714346d44f69813619bc04e4f678c9e13f476a8b6b0ad93d8e31d850709fa3d8a7b2c6210ad93d8e5d18ccd08862cf47704f6182d619027afce050c822e8c09283651a793d761b5836517453d6e62188be9eb337cc6fa4f5792ba06944af4b3197e63aca59acb3516613d565ba8ba296632cc46f04f539d06289c4eb8c269827304c6b486409ea318ec6cc8eac99a306846684f4f87ce0f945d34f4d833e3aa27a5c5131a713cc66458f309e9318ec17f832d1d653d1e645856c95bb32ec56e8d1e9e8b191c17f83070c7219245ffc02d17fd3d0e4348e5110cd378e33280ef1bc53d0638780310e213cfe45a8dd7116d3cf66df85971db200bc3234f3b907e03f441e4f39852a069c6684f0f852a3c3a6e8c1b51ba1322e2a48c8a9e6f02346a04f0787f22f747834f3585f631dc1fb4f3392e206fc4b74b0f9a822c3c6654f318ada1b442b44d2b9a561922699c64f0baa34cc2d98d509e5f0ef41e38d1a96db2cdc5b64d459a8a07dc2dc8ed78b2e191a5a5cb4b1dad33be6c88cee9e5b17546f04f2b9b5a0fc2794c447169a2e9a793c5c90b2a12b475e4f259a3617026e0c5b31b813c8e6c8863e9e432e9c20883d71da13c7e6a38b8f193d3c7617786389e332e9c68d8f189e37193c28b8d269e3317443194f17969a0fe278acae919953c4e140827f17493c4652785af14993b6e31e8ba51b2209fc76d4c898b9216446444f0f834e3aa2786cd1b0c5d3c2e70d8d9e9e130f741fa4f0787ba2e9a782cad517413c0e09d8c109dfb26044be8c1b1df93c062c785d11aa13bfe2c785d10bf13bf64c9898f135226947428efb9d0627644eb8ef1184e289c6144ef98b1e16fc5c88ed49def0a9c77ac4910c812f7e1518d1b0c6537ee01686389bf315a45b58c169caf14543274c3b9312268a72cc989133d39fe4b18972984b30944bc4bc792c625e273ace75178d39ce7398bc699d733ac73f4e7d919639f266cccd91175380e70188ba99d3215c4364ce590ae21ca737c831108530e64188848986330c461c4bc9979230966128e6f1ceb39d46728ceb99d633a466cccd91bff37fc72c8c3b1cad38866bb8e20987730ec6fc8dfa9c97164c7254df997aa37e25ebc6150ca12f665ec8bd6975b2f645d64bdb97b22f6a6eacbd91ba92f265ec8bc8984b2f646124e6f97b239ba73acbd91ce933965ec8ce499d72f646754ce997b233a266ccbd919b137fe5ec8dfe9cb32f6472c4e5797b2395a61dcbd9187537ee5ec8dfa9bf32f646fc4dbd97b236f25eacbd917a93bce5ec8ef298572f646154bdb97b62f7a6eacbdb0f953bce5ed8ef2985730ac6ea4bad98562eb26decdbd0f8d2f5e5eb87c69de736f43e64dd59baa1f325d6cbd70f992f565eb8bd49beb37d453a4df394a237ca6fbcdf7149530a66148a4a9cb7396c5d64bf597ea2eb2778ce5b14413bbe5fa8a2097e326bc5f84c41935e310260dc9ad188130864c189969cc7260c4cc4bc5978a25b2734ce691cc539567348e549cc3398472a4bc1918a236a61bc8c511b92a4643e8a9097cb2f944324c2d985a30da5efcbdf178136f66de87ac97af2f5c3d64dd597ae3752611ca7714f1307e3738c1e97a31b9c5e84a998dd22f4272ece5d15312eb672e8a22984f397450e4dfd9bfa286a54ccdfd143d2f5e5eb879497b72f5c5ed4dbd97ae36f26faca691be937ce52a8df29bef28b46fb4c29945637da72dc9dd1cb52fd64ed8e5a97e3270c5f84c4193822fc2627c9bf189d3a164de8c4e989b26ec6264e8393723132625c9b7189539c64da8c4a97932f244ba4c25984a25925e4cc2512c12f164a68bc4979f252c5e74bcd92922f325e5c947179539be7378bc8978f250c5e44c25984a2f1a737cc251289398e48f8e629cab24747314e659236399273bc9191cc9399e48b8e669c0324547334e79922639e273dc9111cf139d673a8e7a9ce7243473d4c25984a39ca73acc25121d39a647b8e689cc323d47344e6b91e639aa72fc8f11cd539b64778e6c9ca723b47364e7f91d639fa740c8e91cfd33966728e809cfb23947404c25984a39f2672c8e7184b30944644ceb919a309661288b899d3309445e4a9191262a42624c8911891328e4478c48988f22346234cdb9116311a622c8891889310e4438c4499b333646214e039106310a612cc251c0533664428c25984a21aa6ffc86f184b309442a4e5990b2309661288409caf2114612cc25105d30ee6128832987f204461f4c3d901e30f26fdcdfb187530e64058c3a984b309461c4dfb984a203261bc7eb186d2f063f48c36986b1f9c61a4c338fca30d26fccdf9186530c63f08c32984b30946184df98fc6309661287c497ab30943e44bdb97b62f52615cc2b17a9309661287aa9bab1ebc612cc250f2536f6612879697b32f646de4c5194f6314260fc6d5183d2f4636b8c1e9be7) (q (ReplayFast.packedGroup 6 0x3502838cc13088941be0d88638a0cb21a41ef88669cb7276472d8c2720c93d2631d839f1e9141b61988ba2a0d7008c0068edea0d3104460e4f5789fa141c5d14fef98d638d25bacb750c713e3631d8f8d1fdd37ae327845f1bd541761e0833720ba1afc21f4ff19fe23d5c31c506780ba2e82832ca271851418e41f8f7d107941861e283c120bf38fc76c4e3b805238ea82ec3c1066e11025e4cbc9174d416e29c83a30acd3cfe45a88b71e7e105432050598816111261fc86910ce2a461ef811b0c812f26635841108893ebe7d7864e9d9b18fc76686c71d913dbe6378dac966f3acc59b8d5a96332ad458c4ce799ce18ec7c68f6f0a663aca7aaceb51ff63d527a0cdbf1a8d3bc60158d9aa06f40dc5248ef09df7292481b8efa9fcf40dc5248fe69dfb292481b8efc9cbb40dc72e4fe19fc23d045e44dff9e823f846ff4be597ca2a425eccf4117b12eb67a08bac9b7b3d046de4bd59e822f52615cf41185530e67f08c3897b72f6c61f4dd59e8237525fad03717e930967f08f41184933ae7f08f4119d5396e81b8e5a9bef29246fb4e6f9fc239ba614ca4918513bbe81b8eee984f40dc6134dfda06e37f273acf411fc239d266ccf411fc2336282bcfe1106941567f0883697cf2f9c427505398f6065a559cab31d4541465718af31a452cde59b8b711745413e6a78ed49eab159c6bb856b0a0e3d52826c0310c79412e24a84910c7e05ac32050499c862e82823c40707f1411669786111aaa32aa821cc8b1746182c3184c7d98fa18fa820c49d092206527e4c63b1c0a3b827eac63b1d5e3f547e4503f8c9e140c232903d8bba314a81dc04504aa3492803cbe90606401c69250399d1a0262585c5d50c592c6658c8b0a985b190477286c11dcd3a5674a863897c312cc75e4cdd9b6a2e8c2ee8cdc9cb33f8c72c4e9b825e3a6c3204be597ce214c5f24bdb9e822f6c3ee87db17c230b27f1c9b11fc626ca81bc9f91cae27ea5f3cbe71fc33f8431c863d105a03c44154fe1905a0f244154f419e8218f2616cdd518593d5e7ab8fe10c8d406614b90189f133e2432050358ba62e8a5afcb5f17453f2e5f48fcaa067175462950319dba19cc605502f8c5215a2816c5d31da939362ea8e4ca043049c810502b805e08b404f50299aaa3ada813cb8d174d408e8118648a04b25740d6895e9c8f391c3205023808a34aa810c0731a81407e08c8640a03b123c255501b812a027456f8aa917414066075901785023342779cce91c052c7e2a98634985730ac58f8ef2a02b18e4809c1a31d413aae6a986991d5540461d48566a01f3b4c31485c0a01b2cec59f8cce9d23193c2c78e90a017190464b8ed0a01335443678c9ea00f09543244f2f9e5e0fc2802cdbf0b2e191c7b4802f2007053c67d50018c5215ba7ffc41308853ff617f83c107e12ea62b586cb0ad92ca64ce8fdb16522ea27fdceb316663ad25bac63b05fe34a47598b751f193fe631d82ff066e3aca778c981132631047d48a2512fa3f9c4c7899d133626ac0ed8e85174a27647998ef09fef15ac31385c09fcf28947f34ff5834a3af27f9c9710d3625ba7f8c95d0362257a7f7ce051d8d3fb60ba81969ea705ac0cb4ef192ee3bc44c58c29134e3d4a7f5c7c306d21f027adce7b10e23a047ad88ce9fd3152c31a4fe79f523bf27f2c78f00fa1e427f1c99d0d3a266a60fcc8b0ad52f465e882df183d3a5632483031d293f864ae84b712bd3f7e25a8ebc9fbb3b8c34c8cb89fb726744cd81dd03a6194a7ecc6bf08813f5e7eb862e9e433c843204fd7972218c27eac0a71a452ebe5d786529a432e446904fd392e206ec4b74f7789b613547bb86469fa33a4c3234fcf97a20b8460f4fcd9f4a0fc47e5c38b1a49317e62f8e50960f2c1c58c8ba49f93349434780c09f8f2bac33b8eac9f8b346c2df4fb18ca2193c7d8853b0b8a3b127e1cae717413f060d68ea09f7f26740ed899a9f7b12647ddc5d51d953ee63c7834b0f213ed67408e7a9f4f18fc7468d41053a2e825ddc36b177535b668f8b0917493a5632484cf1d293bee5e3899113563a1473f898d134e3bea7d8c64f1f6219442e28bf89f6f2be47524fb19f6218f4327863b018e066c2038fb71ad92b3e7d28045161f0f0431c4d6d8ca231a42e2863b18ba36042fd8c6b0c820fe47d28d251ada2fcc03180a5183a10fc6eb8b4d08be374c5d3863f023604645df8e8d161d3ede31d80c700c23ab43278fb70c822b3c0528fa71f6a191a7dbc6510b8a3eaa7dac4d51f693ec632786510b8a3ec27dac5971c712eee6bc836517762e8a7b0cc971ec13e6e07680e91f360fc27d9c58f0b813e8e1a5834f17453ec631e8fb117f23e8a725cbbf1c953ec63288fa10c7e193c63d845f18ca190464a860318d635ee2c785db1aa13e8e7d1863b00c23ab47d0863f0c9e318c31d864f0baa3eac6bd86410b2e2b3c0528fa70c8d3ebe6a386c51da537a60748de89f5b00bc65b80949f5719442ff8c649f53285c2a78a189f4f32dc6e44b15962a3a927d2cbe907e13e8e0638bf90c753e863288e8918c93e7e03f8ba09f3b18ec5f980671d663e6e17f86389f13325c7c48ba69f3335e469e4f658bce3d927cbcc971dc93e562e88ed29f270d3c6ec8ba09efb0f4c7be4f91933a07644cd4f8f84563d327c6c32706722e8a7c4c6411c0a3e245d14f8b8c92) (ReplayFast.packedGroup 6 0x191c2868d26a203193c23391010306051457d91050752100c82584aaa17700bc31e4afb8c9e119c0a18afaa20700bc76c4afb8c9e33cc3378f411db1440615b82ad0c9e119c14c81451a5e440457d8f6d1d1a18fc24a90ff2206191c882808f21760e8c7565105812a00bc31e51038c9e119c2868d2695f73bd457d90ff07463ab2880c2ad0c9e119c1d490ff2202124432051018c9e119c15683a921fe125409e8299052e0a9c154863d0c7e36447468ccaa1ff12ac203819ca1fb327c6a790fa9dbb0ea47a550c19d1a430476e50fb8c7e3a346a050f99992093430a8650a1d743ac6e750f78ca20a841228caaa1eb0cdc0148638a1e7330c0a5809c9d2b00a40178e94a1e30c1c7594e959d2a191a877cd1b0b2216e2876c02f01313d666118f111eb13aae3248b17163a3aaa859c0c904c9332666490b30c7543ae5e18f7ca1d336446e78ecaa1cf327475950e397d2438a67cc30719f143968488648a1c7332405a8eb2a1c331bc1268eb296373bb458d8d3ca1bf42dc32750dd9ba62bec77650db930e3fcc4c250d98b722e342de50d78806427286acd911995434e3208b810c06402a76bce1b208d434632890450d3e40a2569c0cf094e42f661781969c3319043028e1895df2bbc82a90bd15a6025285fc63f1bc2321c6da8d1b1905419e0389066a17b415485d4b6d8c7e3cb42ea8b6d0c61334e669863e9deb0aa477a4cd3869e378276ecba11d1a01fc7964e1581fe03ec70a4b2d845601b41278f4c9dcf190464b8e051dd21b247734ec1977605ac7764e498bbe18d2597c19b029e302a803c2ff200d4336601863ea16f42dc2e28651019e172c2e4843b085a10d4697863d219a064c0cd8c2f165e3924760863901d23434722c0291c8a051a760cd2f086a10b421d85c90b96171432880cf216e18f48668193033630bc5978e4902d63b04596850d18c6191c0a09030965b19042e286510c7a172421d842d086a3a445968edd20152cb659682ff164d3b060b58641185e0b540678149029e03f459d8e911d822cb40a0810319a53b060a380610c760e841cc8ec0967714346798647005e025a593cc9707e53b06320900b192e18243058ee9174e3b045938b3b05b62e8c6458e870ba618b2724c0cf0c7a05ac320839f0d763a4459683a707360b546178f072016325c20086090c163ba45d38edd029203f40a38ec11a1a2cec31c8ba3191639242e985ab0c593b768188edd0c8e36fc26a8ed50c3e37ba596c0e9028218e464b900707e52cbe16a8f2d0c7e17547658b2316822cbc5968401217a42fc70d8c770c5a155474850bd9d0e19542a5862ca17f033c1f982f705f60be431c86491a1a40ea867c5b319052cbe1fc8c5d1c3631dc2de8b2f219d43362e4843b208e101c866864118ba325a866d0cd0c7e10ec31e9047080e0fc47d285c50ca2033c2e4842d086a42fc63190bd0c7203a40148ea121a22b7c83f83070c92068c76b8c02a1a30e7c1a9903b1d9a192470d8d94a19f3a1c2de84cd0aae195424f8b0aa19b10ec31e9047080e033c7d285c50ca242dc2e4842d086a34bc62e8f071ca219040b58125032e374c15890bf024a34947cd81469fdb0b547f650cb87023492864ce51215537c65ce8df0a18f19448228cab218b0a8c8054d318ca20b6469850c38b2e16e285bc4a9087610b421a90bf216d430603a8f2ca17f0184686863b1ffa18e285bc4a90876171432883f1019e42dc31c90bd9ffa401a85dc09d15be422a85bc4350876033c25485c50ca20ea485b83f117d20fe42e48e91192e0e8c320907f0c7a00a456f50b99b0632da85bccf3012a4156014863c9eef13447bb4fcda1663f32714ce290c752f9e5f3886297b72f6c82a50b58266049422050b38a76096c3285007a00e18ea567c407159d378e6f1863c9eff3dfc31e4ef99df2193a711ce230c75342e0148d0aa15342a431d4b0f80c22c3a835d06b0c71425684a864ea07740ec31d4f9d80c23e72858c02f0c793ef67de863e9e8334bc7a05087a10e193a80cc293203140c6818863c9f4b101c7d24fc79f8e18ea644c3cb19113f3e7e78638a15f0a9416650ad9bae374a855c64102da0a8c6e94beb819a2faa73fc98b131a39fc4c34df58c9e299c2e28a731be9342e826802f1a16191a5b3cb671aa12a7654e86529bdb3fc46f68648a1530e741978eb2a14f18f401780fb04fe330a852c63b073e3aca6fecdfd1451428e23084aa9c9b39343274de99bd218f256fc09515be0272839c63f024a41ca677ccef0c7d2c3e5f9805f161e10fa7f7cfef174542866a78c9e9cff26147f98e7ea13f18fc6da8ec8a13b2fa41f84b4b8c7e17545a58f2c9c2b3eec31f4b33966638525f7c0a317dd426e6278e5b13ae3a0c6268fe3134142662ec8ed4a12f03a431e4bc98c062f2284ac5d30a06327a796cf2d0c7d424e2fe8ba298af0f0462b50918c7203a4022802d034601bc750508f8ca22e9c2fd8c6497ff2ffc323508d89aa16e2845caa51741422683083f2a10f3b4c3618ed4a10b033c06380cd1ea941e631d83a320f1420e7468cb7012d4206328824919c541fe31d8d2515d6094c6cc507d8a7215b283dc5390c7541e629c8eb29af31f0c3e08feb1af21902779ce7b1cf2242473e90651de541de0488d40a0af1e3c03a8790987b30f482b5075818e033c75a50739d1a)))) (q (q (ReplayFast.packedGroup 6 0x3f0c22f863f0ba2179431e8469086242143248143053205146978639005202747468247165e101c08f812117c62d6c884819718f219047d28f071d42130475e51099a5e0ae416c8da709b614cc85dd00f0add2d6e0a191011a16193c22f863f08d218f431c8029028a027459790850c920a6474682470bca2d6c15c86490c7e101c08f812117c6369c26d85b896b7174c2f284210326065c2038c2f18f219047028ccf18c3187c2df4fc3852e050c327863d1a5e314c77f8eb90baa18fc6798145210a19242cb86471f163f0c20383f09f873f0c31e4cf38b2e191c63583c1178618e46c8802d1965342e31e8d0b019e4214324864f027a050c14c8145052e34bc6798c61018e14345ad864709fa38f485d91091f16356a884c63f16e238145d18641176a0d940b58d3d054e0aa46c88ba11e2a303285dc64f09fa38f42868647018e033c7c590bb08920f0c32785d509fa2d6c06380cf1c7a356c70286410a1a191c8848d509c7b14ac66651099992033c0178cb30a5614e48758ccd22122cdc76650bb8856388a7c5cbe905fe37ee6fd901498c3342c327813d052e34bc6308c530baa3e2a862cd5521893e2e6298d4f02fe18fc6088d911786314c067864f1dfe174c6588c6b1f16112466680cd18e93f0e3278f3d1d713186685864f028634bc79e8eb899e74214324864f02860a640a28cf31a5e342c630863f0c9e1754629506fa0de3a82679c0cf018e14347fc86470c7200b40d1901519da2fa4759832f019a33cc87684fd154e3d546668cc7177a3f0a630cd0b210a19240a18299028a0a5c697864f18c2351c85d8f3c98c3033c063850d09fa144c3238e57019a43b46308e8d177a333285dcd271e3e191c85d802f1b222f0c6358cb11f1638f47d290149f172d348234d0b8c9e11a406680cb018e117c31f863d0866033c842864902860a640a2829718c2332429585331a1617b42868cf309fa156c32390ed1f16101c2dc4f8b9d1a18f4324903115f603dc0a78291054a3e2c7af910698c318f47598f6b17d2191c0178ff92029342e3279101019a032c063845f0c7e18f421984210862033c8428649027a050c14c82971a5e332429c8d0b0c8231e48848ed31a9e318460690731a82387c6c880f7054a0ae469e8cc11ab62fa47bb51098c7a36fc2cb8647005e3b64659818b1b220a448844d0b8c9e18f46978d0b1da636fc2c785910b2e191c0178c97208e3b62685c0cd0a7214cc664864f0196031c31f863d019e0a6414b8d2f1a9e17946308d0b057206146088d411afe03dc7028d5b17d23dde7bb8e9fa01e15a2685c5390a6633240cc8e1f185e35fc7028ccf1aaa18846ab85690522135457d864698c318fc0bf818b182235046c88e8d05220a946ab5085a10a318431e80c71a1538be268856698c3421432781451a5e18f46308e2f0b2e101c74f86469c5f34bc0a290850c7a3184327858f0b2238ba74fc0c71d3d38be1838e2f1b2931863278eb9018e318a884c2a71aad421631e908522113cae0b585d50c7d421618385370c9e13448425109a212193c0a28d2f1a163cac2cb86471d3e101c6308439060e0fc274fc64f02860514631910298c30c1c29b8eb29e57193c6318d469a17193c0a184310866342c7958cb31816101c5fb51098c9e050c0a28d2f221218f463084310866342c6598c0b080e2fda630c0cf0c9e318c6a38d2718c232ca768cb99172e3b42884c0cf0c7a4424795d1010c9e051423484310866117c685863f013a053c0cb819b0576101c79551098c9e033c8808143028a34bc884840718c63d046938c611db144263278307019e31746f882d918c61af42688d952002327a6f8c19707e20fd46c783c318d6325c6f84d178c7e332c34b8d16a20b3c9c3244d33973a3ba2749c22d1d254406697864f08ce44046a38d330b2e191a699c63d1a6618fc14b813d1a5e193c2339101193e353c8828183182236445e18105080e442478f8143028a3a7c63583f11c0f2fa480383070c72381c7504e9f9a5e193c23391010c7a441409e8d33193e353c0c18c110c7e0a5c6c88bc31962101c74f8be907760fc274fc63b220a04f4697864f08ce440464f8d4f1a66060c31f8d4122120a640a28d2504923a32882c64f08ce44040a191052206191a882c64f08ce440469785971a8d4426697864f08ce440464f8d4f1e8234cc09e8143030e06346a080891db14406699910102860a640a282972212193c2868647220a06340c3850709fa33cc31f863d15f643b40178e8d1db22ef46df840317ee031c32481910c76091c1488ccd1ebe3a7c6ab51098a26193a883cbe91ab54026804864ea0972de47744e3d866e38f42244d339a66191c32784671a5e1434693510599e64412699cd332096193c23381451a5e0ea48828cf30baa327a85dcd470c9e42ec6594d33a096193c2338143028a1254255863d080e193c6319102a097193c23381431a5e063482586470c7a34cc0178ed89a67193c6df85d51aa1440e31e8f412205422e57a8ae32115412e32784671a5e14346935101a202191c32784671a5e193c2868d26a203193c2339101031a033c0a182971a5e412c699863f080612ac77b8afa9a67355424a8d330955412e327846722020634067904b092a100c255504b8c7e0a7c0a1829715f718f46c89030a203193c2338d2f2202) (q (ReplayFast.packedGroup 6 0xb642b085651f2e36fc60190870c7e440c7a9816b1b9a18ac87f4f978c7a1354323822d21ee18f40668f9709aa191c017822d03fe3b8c68f865105b234bc3278ff50ab209348599081208a2b846919111205618fc6f28e8c9feb03347cb86510c7a1354323822d05b215643208ff51b7e43dc1269051208a193c2ef8631185e12440cb5051819a4434579863d09aa191c1168ff51b7e43dc0178b0f1b96315c5fe86389feb2bcc2b08eb90c82033432882d90ac2193c2e490870ba2440c78385bf0b4e31aa56dcbf30666372a719c5c91d792bce57984d50c8d2bce268865105b20334579819708ce193a579c64f185e033432882d90c92092c5799103195634bc11681ff04ca3e5c886855908d238cc63c8c5d15b618f46e5864115e22fcc7fa860918d6307423b90469feb192431785b10b4e363c6358f2117d23fd2579c65105b208b406681ff0c92092c13285650aba2bcc327845f08d218f431f8dcb005e3bc404b863920a23fe256dc22d08be11a431e863f1b9600bc56d8e8d012d3e5e31e8f9722161944066864f08be119c7f6863e9f2f44348858651019a3e5c26a8647045a07fc0178d311a3e34bc56c8bff09a219225ffc64705ae092c5ff82650c72368462b8dcb1542025a698d10b1f2e194487b824d1a6143de2b2855d1ff218e40148bfc9a633e5c885865105ae15940668d3109aa43dc655864705460a7c0ff802f0c82099468f82cf05a22c0c8458d631bcb13440cf86489f2f193c885865105ae15842b2855d019a36fc7a090871a8e17242e584d50c8e08b40ff84d10c92092c6848f9704ca19041308de520563e3c5d08e8d176a18fc2ee85db08122e8c8258c2f211537961308de51a463fe431c510b8c9e171406685610aba442c64f86250c39442e16b845f08ce18fc0ba8196a21b443411684d50c8d443688684db09a2192426a910b221e15745c3863ca117065c24790fe970f191c066902b170e092c596910304ca36848458aa91f8e3e6c6858146970f3a3c3274f97848609741324fd78c823f5c7bd8f96a21f443c2ae8ec50ca21714327510fa21e18fc327910d221603345c38f5302d6444c5c7863f024a193c2b084d509b613443238649045a2cb41258265210a350404f8d4f1f863b52842ce8d211642125c7c46b0c7a372c6604b87a21e18fc3208b8722262e3c21a911509a2192288ac5611da644340668ca12216092c203855d09aa136c323822d165a099488a8e8d15e616fc30f861d1a1632aa7facff51d494456815863c971f443406686412226065c6178ca1080e2e1c327910b0ac23b546a385d109a219241259045085a03343208b8b199e402c5f485c71ef63492889cb870c9e44342b084671a8e444c2688648a22712442ac85650496411431785b509552e1e3278559170e124488985e50b6218b2889c5650b6e12aa5c3cdbf0c9e443488585590ac203346508197080e16446178b8722262e3c2f284d509a216c432386490c7a18bc1168bff0c1218e46588c970776401c1fb51138b6218b25c3c5590bbe16c4316510f8c9e44342ac8565019a17548878b872226190424c85b10c59444e3278f5302d6118c24a90fea21f442c2b080cd221e13543234b87970e13543234b878c9e1754886910b0ab2033431e8dcb205639342328349170e444c88a8641093218c43168b4b0c12409a88acd2f0ab2444430890d109a21922888c5d51c3a444431851138b8a1942888c495032d44362ae82d92219443e6028dcb0c7944363288ec50b8a193a885c5650aba3e727bbcdb10c7d330626a86469ac718fc7468cee962b2c546b14f4d845609447a64e1f97161ac47834b8b87ea0fc45c58c96a0e7031c6315107880e0fbc1f4908896b7437c2554fc38b2e191c017863ca207101c2018192965b0a645964c7f97d20bfc63f8d24a00325dc7418991134937c631d805f1a492d7e2488d3499e314446785101880612aa64ac45b1929400e0479002953b09247564f5b8c82241c8328f5aa1e318ec29b90f09aa719246b18d5303ea2a72884c16b1d1a19045de8cf388262e8a685c1450c9e342c31d863d018e318c3278cf31a1618ec23480c708be18fc2188299028a442420391010b22163c2cb8f070c8e19047b48e431d1944063278cf3220244242038d0b0c76031c21881451a5e3b4c2e88b5f032e31e42dc86411f4a37c47838d251d7a0954262864896bf18ec06382bb1f4a3492884c64f2202342c31d8cf308d2031c22f863f0c7a10842188143028a34bc719819b2212401415d82d9185e31e480785c11da635fc75686410ade2e4430f8ddf199e402c1b78b5f1d7933ce685863b018e33ca66ec17519ba18fa825c641192e412c8055085855234f2679c64f028a33cc8424f6f973a371a679cc630c79421631e864f1a5e314c2ea8d2f0c9e314c77f9085080e342c31d8143028a0a5c31f8eb91a4e33cc3238f6f0c92424480383f09edf0fc47b78dad199213448008d94a10b050c0a28d2f210a349c8818646a10b193c631863c9a17193c0a28d0b210a318c31e5085a10a19243278143028a3f0c218863d16b6421c6df85970c8e3e2c0178ed9080e0fc25adcb5b0c9e44046858fc30bca050c0a28d2f220e38cc88482d9201e15a435e856ea20f101c7fe510988be18fc234863d09aa191c7b4802f165d2d6e32791011a16) (ReplayFast.packedGroup 6 0x13443248255207e031c6928337070e37ec1e284a507e1305e327908521ae18f4698802f17e6031c24a84910c7e190471f8dcb15be318c5648c16a10b435c3239085018e135416c82d50c9e165c2868def0b72421c2d384070c56174c2ea861f0c52066c31f856f02d62d845998ba316e23e1c6678b7f0b92107465851158ba6421a842c4030c8e135432785970b712e3e7e68f0717d241fc32050d7818e194432785c521ad42ce859864ea1af3b141c486511a6231947628d55199214d47d8864917e6349481fc045207e435a84eccc9213a349271fcf6900e63eb25e0cce51886412c4678e811cce3bcc5e68bc09c8704645d24f518c7a009407c8cfaa0933324126856e982f2fcc60b8bb50652412260bcd3117e6305c1be8f511c863324746856f013a38fc64551138a6a1872552cf69154a3eb282fc63d078a1acc82f503f8d6618e260bcc170ad13e4e3c787911f72415c7c94d81986236025e4ce031cf938fe19f8e3e9b0339cc7378d811cf931a66198c350fba3fac5ec4e839d062b62828cc311cdd34c65f9832f1a620ccc82886390c92011412a80c71a49442e7898de2a0a3193c19986391a62192402286b7064a2fcc32885c51e36191c2898d971e3e30242c8863d20a200b46fd80e7221642446f28c6917923b143208cc9194a31ec6eb903f215a31547558ba495533be47834b878b92324a887c02d17f942b68568640978336845e5897b1f1e263c4bb89ab17812aee7758abb1a792f064c58ff49e173c2c3195037a09621fc6214daf8c8236646d750358c5e18b43059034987b18248055059974e31ac82c4f2787863c9a69dcbc7132239fc84dc9ab17e2426a6d7ce4715763baa55bcab5156e374a738ce711ac52dde5e68da09dc71f0c5f787c09df73bec5e390db13223b8a67ecc43209533765e58f8e9b0333a47014f5b87f211b42224c1997d23792698cd31183203247ad824d1b0205b432081750c7e2fcc1978d2517d23ab4199863920761adc19a83250c9e33741b78cfd16de2ddc2688dae9b0330647ad8bf3065e03241268d2517d236043208d3b07860b6488183f5192e31743274d3b98323d6c5f9832f0192093469282d91a763e940c94b95a08a3c626c0cc191eb62fcc19780c9049a34947568d31185e1adc19a832502d636042118437172936060b5863f02c22fa416c824d185e0fc43278c7b0baa32ac697903f1aa2433e8678ba29e130fc47848c6a9eb73d6c3208d810c9d3d6e3288d3118f6193a5cac63f0c9e3cb42ea835118a5306619a832506ae30626f6cded17293cfe79f8f5a9cff37b473f5025a04a30f2779cf3f1de5443688690369df737b48868efa9fcf44347f34efda21a3bf27f0cf3f204a37b47f04dffa04a37fa618d02518612fd68868bf4984b3cfc8128c24978f37b45e34ceb9e7e40946754eefa21a3bba73acf3f204a39d25e2cded178933668128f3f19b1380e79f8e0297cb2f9479f8bc0986f3cfc5f28c36a0973cfc45f4f8f9bda259a6b1d10d13a92f9e5f3887897b72f6c426508b97ce21ea581cf3f11812a8679f88c29b4337b44b44bff9bda25aa56cd10d13ad424e88689d89b872f6c425502794a63d625cfc98f12ee3b8e4d58ee29563039c0778ba49e6310dc1f84c1989a2307c60c84ff1e613f362de8fcd0b7134c65f98d31199214d43288ab105b203247e5819d080e2fdc6ca8fcd971a363a558c3251a62306427f8ab107520cd47984d31956213441998639065e2fcc6988fcd05b20324126819d207634942038be91a7636bc1fa8cf507862e7c5fb90271b293f3655883a909a20cd41928c1e9a633a3c3274ab1956234c435b8335064a2fcc29a8c190ca213fc16c8f31212a033c21b819b080e3f32698c6b7066a0c9469882d90ca2193c2e28dc3212a424a698c4d1066a0c946458c1f06aa15ba558c0c7032d2c066558b011aad2abe5578ab11ba5442e1e280e908821adc22250519aaa31926f2c639035603bc7504e2580b23892800c3c7077a2e9a72dd10d130225f44ca89a91d0a2fc472d8efd13ae436c800502b9f8633fa888cc8317452b6e2868ed29e2b3c5460850b38a1a349a7faca251f52426a771c98b2137443484d4dbb874612aa84dc9a721353f767ee86469fe333d468d4be597ce21fc5f24be797b6214c5f34ded9bda191c7f88dbb0c913d3e1e185c9087d305e2a48c1697b72f6c812c807019e20126ddcdbb204a18e25cad10d1302264c6208f3f118e3bf44d489671d0a2f2c72d8e7b13ae3a0474188cf134a22fc4c78c4312f621c44b8886910ce2e547a74d23819e3d1a7cbcd2f0b8a3ada814c611205136ae32084091c0a333a7f9c981132626544c28ff312f543de1e383f0968f2d3c5a383f899eb0fc45a183f4a21b274c26d89d09e0b3bdc08d8dd295472a8c7824af38aba0334579910d19ea193c22f846708d218fc87b82d91b5635547d850f7832e3a2430e4cf595e61714327510d95e644342e2864ea21b18f45798561221a36fc67a510da21a1354323510d805e08b488680cd21ee2c3c6e58c5717fa18e2579c56115e618f426a8647045a00bc7cb8d231dc60f045fe86389dc718f4066910d15e61354323802f045a07fc2b08f971a463b8c68f8ff50ca20b6487b843f049a42cc5878e4115b62b847a881a90c71348e6df8eb89f2f3fd4066865115e6))) (q (ReplayFast.packedGroup 6 0x318c5f491191d5a2b7c83f83811a7236a40608647159636625f8d0cd0c7a193c0638c631f2a435c8348fb70b22165c7e18f071ace325c32383c5078213441fa86390c92381c81d4fb7a19a18f432780c718c63e542dc85bf17ee3ebc26d84d51b1e169c68d86490c7e191c5f4900718d63af412a8fe3018218e40d68fb69f2b193c2c78f94a19b193c86680610c7a2fc420380c721be10ec21684350b8a17242e5865120e63a448178d390806191c5c78dc915963da4617822721822ef47ea816b0c7e3e8c7964fd58c82325c1f98ee917d20de47ea50cd8c9e18f45f88407018e435c2e286c30b92172c32882d50806066c81a83c50782441c31c8dbf0052017c04e8c63165e433281acc2f183a30d431f816b0c8241a42098d1b191640d25f8cbf10ca217143274bf197e2018432780c7216e10ec21a863d20e634e4817864707e236b463f90e4a05f193c2cb8ed505b2193c26a902f1f0d33461498cd097e32fc4323864f0b96172436182d5018e435c894863f0baa3b8c61a83c1084a0eec31c8d1b00be2c2c7b48c7d19153c4676c9031050243aa61ac44717a610346458b0a9dc718f40638c2f092a12640cd8b5f078a0f041dd86391ace017c2688649159e37ea5afc2d50c9e435c2238bd3081a322c6d88d55215a411c62e8e50a2532fc44c386470c9e17242e286c31a5e031c3d4887f21ae3f945d69129127e2d7c31e8f3b005e2b2c7f18dc3159a09247718bd9186a409442388611e2205ac70f4f11918e422c6518aa111ae294c16a8f1118a2308c6fa8df317ca193c2e486c305b23ea45128641120e41948348e5510ea359c68d8bc519b6134458186491366234c7c88e6b1cee2f3c5ff8c2110a6216c4388c432096233c7368e01179a368477e8f8f17963cfc4708dc51616383430485531d2231aa5afd129127e1ea47f28bad17e2261c3238a5305aa3c446288c231bea37cc32785c90b8a1b0c16c8a251a5e031c86b8c2f0c7a3cec0178acb1fc6370c56682491dc62f6461a9025108e21845af8e1f855202946538c5d1c3e36bc7238eeb22422c5c1e283c11e2618e402f90f29c3f387c5c5863917d2017c0604b5f918e21fc8458ca31542235c5f28fa90c82241c83290690932395443a8d6711c22f1466d84d11cbe2c0c32489b31cee234c7c88bcf1ca62ffc7008c21179a368477e8f8f17963cfc429885aa253193c2e486c305aa435c894849120d22d7c6b38d1b0aae157c3178e91225718245d35129831e06245f886470c9e17143618d2f018e435c320863d15963f8c56682a9049202947238ca71b5e3bac6c68b17078a3dfa7f1cacb005e38fc02a908297e3193c26a85970b7131066208bf11fc626a274ccbe906063a643244acb95922b2c0318faca24f2e745d34fb99f722e8c3c7834f0f2144961488648a2470f1468583c11b12051a890c6411b1a0fe488fce511ba5447626a85930b71446e68d8d5ca2332fa4664838b1a49445e31c805f20bd3e1e2cb84d50b812cce1fa86b107f12d861fc8477088135ce31f90b51ae537be1e085c5087d3f46678850d1fa141a61dd9068a05b193c281902c9aa70a446a94b8f818e066a675ccc91f9536065ec8d809b7b35541598c649b67193c5d18f571b652f266188bcb1cde3e3c674897d179130ce5f38ca31542370c6ea8c33204a211c430887519b62c0c46c87a91b7a30c4737885d10e2310c82588d51cd639dc5e78bff19d2380c4688e6d1c022f346d08e5b1f1e2f2c73d8e8119d63f9446f50138056404a810d0210c7d3a7e32784d50b2e3a7a842c9071b86217c845864120ca21d46248aa111ae397c73b8bcf17fe31a4812884710b621c46238b0311a6394c7008bcd1b4226044c98be51cc22f146108fa9144a3cfc5e58f8f12fa34ec4c78e73135639f45f88ff51c06262c67489771cde3f4c8428c309d5b193c0178fc30c8e2ece26a90ba95eb17fc30e50cf880e3b6254ecdbf1f8643ca669c4ff1e8d2a9629a84d120213f1e2878da89fb719244d98fdb1cb5412661990249fbf16547ef4c69975a31a27b9c1011a2d305e678850d1fb92f265e48d3aa10b3b8c5ec4bc9979239ca7c9c78f0f2201fc7c950d7a1ae34c431e8bf3210a00bc60b80c705b20b5404a864f19e23dcc82f8be9209230bc0cd840718ba363c5678d950c9141263278d3117e618f401780c7012a33c47b9904909a219247e3903b0c713dce1c4837d18ea3dca7e3cbf30c7a00bc04a8cf1013a1acc19b832b067e401c1f88fc7080e2a940cd8bbd19a62e8a824cd3117e618f401780c7012a33c48248639153a0ca41be8d18953b34c45f9863d005e031c04a8cf10c9e027482f8be9008600fc7e6840703362a7431f845f219d2a7631e802f018e027404a8e3f200a05c48018a9d15f22bd42e08de7038a070c2d78bb2a19f193c31f90cf0baa2d8c64f50499a622fcc31e802f018e0254678809d0d660cdc195833f20be322c7d2904903363ab46698dd91549334e327863d17e6174c84390050c7e117c66950cf8c9e18fc2ea8b3519a6433c843503f8baa18c2669c63f0c9e177464f842919a5417e5758d2504922a9260bcbf30c7a435c60b80c70c9e119c2018dbb031e318c77c905f09a2192412a903f1a49417e698863d210a00bc5f98adf21ae193c2dc8dbf0b22417c5c74c17a10a435c31e8bf3182e) (q (ReplayFast.packedGroup 6 0x2a92742ce8521252f3e5e78bfea137262c84d4bd197a218e2861c4d5218536266c4864e9cb73efc72d51199c5a051a706c45d1c19447688e911a9b13362488c863f1c9a3eda88cd1191b1230d47d0840708062e3a61acfb70a26362461a8eb91e3e44647d090d70b223eac3288dbd211e0eec8904c3588d23eda630cc611da5362688c85c50ca13c5e24a84aa95ff18f457f8f169d5b18247564f1781ca2bea7a5cf070c8205ac092911f87f23c1c88f51198c7a44647db851308d23a447a58e4d1b2e42cc75c86471e2e0f046c48c349e2f435c7db84690a263a442c884491e2e43940a08c0d080e3cf2606ce9b0c7e0fe47838d95169a19043248ba7181a40645e18d90a1cb3c5c74d863f1d22342c0a380e90c7243942038403171e06140b58c56a1cb3a6c685863f028e03ac1fc8f0721ca39443208185219a42b278bc5b31e2e346a866c2a71b2230327a5d11900c218f47db82d90a26446486f8469205e191c74882d5018e144c86f8469005e3d2c216843b0b96172486685df219e439420384030b6e33fc0cd8567185e3f2c85f8f6107e543961f88d95200e4392867c5b30b620fc47e58566a19b3014843863f219a16fc2e08407080613440cd864902d6424462bc641200e2c9a866c6290ad243342da83f0a23318f47db851321ae11a47488f4f223242cc75c843f18ae191c6df83c518d60eec61a86391786169c334802d219e382288cd1190c7a435c7db84691e9e144c7489035078a31ac1e083bb1786169c31c8f870cd2191c0168e09080e32bc76c8dbf050230147914e099f0e191c31c8d671b9a365426d8cc30c9209540d18e0918cb0a4c6b05035818e435c2e58fb708d23d3c16a9035183a144c7488c6520e6101c5f850738b963edc28984691d220b5486b83f107f241cc7248b251ca22d34323854d0a96322c8568ba71ace2ce415882af07aa13642ab835b1c1e3c7432a51198c7a3edc23485131d2230d406391189c930fe47838e51169a42b468d8d551c9216fa61ac3c518d60f042d386391f0e191c0168d990c92365426884070b8236fc76c51198b96435c7db84691e9e144c74882d5183a40d463291190c7e30d424a819b080e2d7a88ccfb70a2611a474890d72232066c203904707e241cc8908b4d200e191c15882af1ace383c31c51199f6e0b6428984691d22435c20183a907e241cc8908f4b200e446432382af0c72383c8084ead89323712632cf4f192e3c1c81a904717e3100c0cd50cd97d234947e5839f0ad941ce26a90c29f6f193c7db9073018e43345f8863d0ca23b1466480611f9636f47d88c6508060fd45ce8c631f2a31aa839c0c7219a3edc5f886511d8a33240308fcb1b7a3ec420183f09f6f3edc5f880610c7a43348398ead078a342c6dc8da5028d3ab606390cd0c7a2fc416c80611f6e0b5475690731f2a0fc41f9840708061004202819b185e05ac31f85d51f5e16cc2c88fc32056371c3168c77013a2e742a6854b174e3df432a8b4d069a3b3a7dbc641219a3eac5f8863d00c241cc86680c71b7218fc7db83c50862448c54e8eb89f6f43345f8863d00c241cc6dc863f018e19047ca8fb7080e100c0cd8c2f1bdd36e622f8db89bdf066c6858f9500c240146a38ed3084237bc75e8e450c72322472584c30c92191c12a8dc9005e3da47f19003165e09fc72781c505223002722c0e91c8937be3208c9720160fcc774861f17d20de47c3905f0c8d3ede5f8806117ba3c1c2c88fb697e3193c5f886510c7a433406390d71b7a3ec40c78467087e37bc1e28639005238ec76c8cf11b7e301a634cb911da52fc631e90cd018e435c3278bf1080e100c0cd8c6918f205ac21f8b0f0c7e441c6318dbf1f5d31a65f88403018e18f4203819b185e0b5432790cd21ae19048348c69161e017c031845f0c7218fc1e08d710882361c2c88ebd1c9612fc3238fe3177a3d5c6bf8ba29b0f19043278d1b1f0e361c32383f31fc60bfc74c8bbd159a2fbc7ab8ee51f2a44aa634d0d70c9e19048348bf10806031c31e8407033630bc86682d518c63e5463483c507820f0c63586391a3618240148dc5013a2cbc31f4c69a19a0b5416c863d0c9e031c6318f9517e2100c49f8907118e2f9443f864120ca2f9c6518aa111ae39545e290d720d2101c0cd8c2f10a63ea45128a670f52314421f844108be104c31f88e11fca3cec8028e5f18d2370c7698d7f1cee409442f8bcf108e21d45ff885b19b63cfc5818bcb11a63e3c7298e01179a36844c0897d1cc626545b08ebd220a0fcc23a87c317b2329453990271a7639cc73e8e0319d239bc61887dd201e191c5658d831ed2442425f86389b07031c56580291c76326c6c1809d20063eb478981c52212092425c91252045403e16c84d51d3e403c1c1856e994b329457a510597d20fac8038639220a0e041c583791eca3b92882d05f207644143234b618c822e9c64b8d1b0c120fcc7c38ee517d2191c1bc905e97e3193c31e90cd018e435c5f88b0f00be117c31c863f078211045b08ffd16660fc45a68e99014a3f8c3238fdf22352d8632790cd17e22c3c86b863d08be18fc02f86390782110416a80c70c8235c462e8b3316c23c1c236911d0b223af45b28647097e37647f14bf185b218f486680c717e219047568fcd07e2135426883c50782191c3248d998c7201146fd4ead8c9e) (ReplayFast.packedGroup 6 0x36fc0748de9080e063c0c58cf51c0e3ec265ac63d1b7e2d146358449169a411c65a863901d200b476c4b45887e2d1422150cf8bf614e430e50cd9b1218ec2ff85390c39377e6ef8f8498af033c72b8359012932e665c8652981b2fb45d04d31865e34c2872c63b0a72429265cc6390c8e008c76f8a8f197134c6698863a9a9b3b8430e8b3d1a99423e8478566a243136c752508f8a12307a7d5c647130e443286bce3903352e3e0ba8198996b0bfc80083f29a6734cc6674d499a9232d27e0cfc111c1435674690d49d7731d46664e759ce639d47f589089ad735ac75d4fa18c7614dc7aa507f8c760cdc31d83c105fe388c2234ea788d6193a873c63b060e439a646cc8d0c7d2a56720843e966b2cd431f4f2d88ce193a7c6c4fd0a0e3e32591cecb16463cb2755c5c50c9d2c763248b1d1d562a5475381f503f2194a714c55f1c51413627e904c9cb719244d98e5a9543193c5ab84fd0a9235fc2e98d190b6218b256cc4131839413631d8f751fa2318c31c8bf305fe339c35e8ec69d63342c4634c3b8f863d743e04d01819a0b5c6804fe1835e01a4750509b92fe25dc4c9909a9cc3370c5d69049108e216c43b908b11ae397c4388c4711a6394c7328bcf19fa233c7408e6716ee3fcc4be8eef13563a145f28e69178a30846208bd11cc21f0473a8fe1178e269c61d4ea980d23aa2777c991131e436c4bb4da98a6636a27c0c63b1dc214cc6124dfd94e6409a6d4c5051b51416e581905b0c7539766648d550c2632aa760cec10c812ffe0668dcb17fd3afe233864e9c2719048068fc90a5e2e8a806c641201a384c75f4d818ad215243208d19199a3602738c3291c820cf40668c1e9d7f381475f507b960641ea6c0d00d1c260d8c75f4bc98c823fac8328bc89a77378c76c4a9187823072555caab1a81309631d8ba30a563f225e4c9071baa412461c8c4b10ea336c46c884710b621c467e88d51cd639dc5e78c371caa2f144678e6d1c022ddc4c08e631fe618fc4708fe51e7e2f645e44e799cfa39e466e4e61975a412461c887519b6234c7298e0116ee211c42d887119fa233c7408e7b19ba25f44c78be711ae397c73b8bcf17ca39845e289811cc63fcc6208bd106ca1f0c612506d864641b2639cc730ca1407e80f8a90973f2eb48248c3910ea336c4698e531c022ddc423885b10e233f44678e811cf633744be8be711ae397c73b8bcf17ca39545e289811cc63fcc6208b9f1a7635e46c04c3b9d0630ec7388e5d1f5237f27fac29119f2192284ed09d17493e667cc864096d32da459b4c4f934a3a0c6278ff513423e047774ebb8c8e3aec75881a5209a347a5a1ce1116863442831d0630c7e3cec31e509d8c7200a40078cec98bf0bfc1968d5a95232a4462f4e11860e0fd280fc3df203d3fce4c08ff299c7091467150bfa22242fa552ce971a353d061e28f411db13afe2098ebea1972fa48654b058c7a3b6467d8b051b214446205840d1a364442651d0df08912e6e6978d0b087d3ed67018cdd11a23ed2848cdcd21223c4a851c3a9092a428a721ca911c854186830863c9f83112c46f4c4997e6018421f5113869a3b2266fcdd3215a04dc2224b35966a337a6ccc0ef21d542465db8d1a9e1b10442098f0c9e033c043274b0396060f0431c863d07760f1432784670b8a100c8598647005a42446cc86492226134429a90f9196231247e08b9aa1f3395c2898e3098930f046248638a123193c2338b0e9af735ec3274b03818e193c2e28b0308ce42cc32384032122332487c8ca30c3a19243018aa521620fe41eb84771962111472b8e10a123424432785c5213a2b6469250919606193c23385c5080636ec8488aa107f92b662018be907e142763278467161d2c0e063840316060fc4848c64f0b8a119c8598647070e0bfc183843f0c92424431e4b038c9e17143208b030806427474784672166191c56c8d2520fe43e412a8649154a42c456f4b038c9e119c2e28b0e954311b423984490712187256ccbe907e1328e664825517ad31265f480451a6e3f3270bcb4d1c2d364e6c9863e9903320431f4d6380562ff2577c63915d62bbc6924dd79bae1902628c4090885392e725911aa21b44346285027a04e31427accf5918a13ece5d38d1b1f6537de5778aea989b33d48934c259fc230944c689a71899312e43a908a97b7211c5ed4c4d9876313272cc86910ce30fc72150af852242ba7cfc0c72205404e8098648a0af1e3c3c890571f3d401e803910307e130a61f880c7200d39fe2868e9ea0373f0c76c4e95999209241298e9520352f1e5e38e7e97130fc41fa8b89192d44368869026989b31346148a271cba39c472c8c4aa027404c31c4eef984e39c46fecdfd1ddd2fd65fa8df69ddf3bbc6fb4c2997ea30a2625cc4b1ac5422e8458c4897cf2f9c6515093a116328a5edcbdb10c130e65ed885e9b87370c42f4c31986230e2627cc4f212531366268ad8989331245504ca399462a82623cc471605336e66d8b02a18f34bc863509d8a724272802d0050c7943fe87f81969e233c4431e4b3b8a262cea57fcafd15fd3f462898fd09d330bfc74c4b5b886a2d6a869cb7d21a53d360318f4ca1a334bc8684c358b2216e27dbcd9119652e7e32389871fa62e7a825c4ff0a122e8a7f9c9931fe6261a622cc4520952ffe86186469e1b322c7864aa58a26))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc56b4aa78c7200b46648fcd09a234dc32490a9048e40ec7598bf319da3da67b48aa71f592b5e31e83c10c72193c20390c30c8e00b46648ff70ca20f140c1818d1d7e2fa456b863b049234dc12990f900be404460a4ad797d218f41e086390c9e101c8618647005a332432883c5074636ec1838e070c922b5c12381a317da3b7c5d090791cae144c7788f170c7d41e631e83c10c72191c01684071df2159c63584db17862b747898107157e125478a4e39972235427fbcb030c76063475f840720f63fdc30e8e390c8e41e46dd90a31cae188c62950a3960618ec2038dbb0746193c30e90a30c7a416c62984fd0a0e318c5f98f9d1a9a110a82dc63d1b7e2c0c31d83a30bc6416c83e910f16d62dd2851c6231aa136de63386389c73193c2cb84d51c7131b66a28c6d1b6d41e6203818d20f63fdc30e8b030c763afc6dd90790c72428c203907b1d7e2c0c31d8dbb1fee193c31e8e9d17e634c45ff4e9d960618ec1d1864f0c3a3a745bc8f630c46314a83ccb030c760bfc7a4863d20f22fcc6e550a38c9e3f443118c529fef17143274c4998922c0c328818d031e13443248d3703063afc2038d2f0b9232fc6558b13052618f47fb8d310752428c28990ff0c7e3bd46c890810c8e3d347468ccb1b1a2aa432050818b2e42327fbc4071606194469b818d031e13443248d2f0c7a41147fb90811a12349486186469a4b3f8c31f85d5092a3c5c2ab863098932c0c328818d1d7e101c6248d25173634c431e8e9b1cae349c32383f11f4a0e1c82f4e9b812a135485886469a4b3afc6248b030ca2063469b840707e23e946148d250c720e1c21f84491d36051c074863c9c37164475f8c49160619440c68b9b080e0fc47d285b9070e34dc6924ff78c82101c2e4901d18ba325a6c9c17502da445a577c63f0baa117c31e90091c9a36e43238e57005e031c5878094a07b3d5c81e4e0d8c72017c80a4b938c7e37841a08db51916320c31885b116de15ba88bc0c7222e193a575cbe901822bac12a8c6c9c172fcc0308446a22f362488b8e0b22060fe280ec40307f1382e31f845f1b12382c32891170c82102480e8b93192e111c70685db0b1e2fcc5778d9308063fdc70d83f1219634dc2e14aef97e63e7c0c9900707e23e945774b939c16194480e863f1b12445c3208c970bb6163c8818b9316b6018461486389727163c31f845f1b1219040cb8b930b7d2d6e037845f091e41545ad8ff718ae17e280ec63f08be36247058651222e190420485c9203a325422490bd00c23fdc201837d18520fc431c8be91bee432a80ec5c908be19442048449217a2fcc7cf8193200e0fc47d28639070e37dc6f84ca39946111a705ceaf0c9d42f622e8d31089138366988e0c95df0e1c57751179b12445a768c63f0c8210247688b9318d5445e06391170c7e190420490bd1c16440c6358ed10b79382e06391172206436256fcb7f170a418a777c97d1ddd305660a8adf1c16027265cc1f5197142f624790bc9d5b346c7565117a22e13543238e310c9d34de12a8d36a22f18fc88b864f0baa421a709ce130c754036194900c95b72b6c3274ff79fee407258ec6510a723b1281dc3a30c76017c067903b1606194274ecb030c7614e474e4d8198ea360274ac2551d29417e82f863a962f2c5c58e500d96a640327f0cfe10c713c5e7fb8f169c6f38dc32750af848e42ba6dccdb90c9d4076201901c9e5b3cb488050cb819e432a814cd2f2051428672b90a0a0f32c0c83c4ff788c6193a718ce570a2638c288bcd89222d323e6df8c8ea22f18fc32091170812193c06385b70c823fdc2c78197185e2e241e08c6b0c7234cc02f8379018e348288bc6cd0c8e16dc796848f018e445c2554d21a07613443245117960619441d4864f0b1e18f45c483c117d20e0488b4b939726348274cce991bb53fde7578650980f03347204ab98c7a40c476c8ab91e25377e31e802d19363c4c76c50538c7201046fd4ceb8a7233aa757ceaf0b8a433c063905315ea1902757c53919d718ec063863b0b8a33ac86790530c8217fc30e4ceb8c7617148678ceb018e440a675c63b018e18ec66485350c9233ac1f883c10c72011402f8d2499d717148678cc90a5214c45f48ceb08be18fc31d90531606065c7578c2f1d1205d46ef4ceb99d618ea829cb0320a533ae2e28b0f19d53d9683c8198a19b0bfc80083f09b7b009c03c8096a03736fc80d4adb8b2e2b6a867cd890c7614e48674e619fca1ea43ed863b0c8e261c7788e60a19f433c6de90cd0c8231ec6c4863b0c3a3b142fe82bf05820b647b28ebf180e0e8c71b90b31ec6141c27e8ff70c7e191c7af8e289ecb18743208c7b1eca32d4067855f21ad32d63208c7b0c3a3d9428686470bfa18ec27e8ccd1fee389c7594f659a8e3b4c6308f65080e033c0cd50cf9b1218ec8678dbd219a190463d85910b1e165c31e8ba7196a3cb422f85ed0c7e33d429c8ec505b2348c3208c5918d642d46e94d23880e16dc0cd80cf0acd33d6323833d065233d429c8ec505b2348c0cd4cb58b1e16446c4863b219e2e9c2cb86470c7a36fc6de90cd0c8231ec65a8bf3066e0cf41948d3121ea18e47d88cf51db20f142228b4d07e60dec1c283c519be31642db840303361a4c60f4cf59a620ca419e8bf3080e062c67a8e411b960dec1c28e571e8d3ec62cb86470c7a) (q (ReplayFast.packedGroup 6 0x371c8228aee9a73193c31f85d51d2e445c757865117860a9c5d38cab190e34bc6598e36a11b193c6c485971f3e42325a5cafd1d5e193c6c9863f222e0f146c48e95185e2d2c268864915de434470e8dc70aa616c46014b4b95fa193c6c9863f0baa3a5c6c48f9f1ace32341fc4f3598ba18fc2ea8eaf0ca2095469b86490b72359c2de8aef1e6a17a4646840b169634e41fa8b2316822cac7434d93818e3abc328864f1b2617246c48aeb1892440c3208c2f18ba2f745c08d371acd364e6c4864f15fa3c040638aeb1892440c3208bdd1b262c3c7258f6d012a053c72b8b7f1961364e75786511b12440c5ee8c49185e2bf46c98f010c9e3c6c32390071c5a0f0c6358d1b1ace18243178e310aae386a716c64f1e0e144c5bf50079b1218f47578651078a321480e90071c592bf66c4864f1d7e18f4757865108d21b0c22f88530c7e031c79d8aeb1fca064c320840717ba31747258afd0c8e261c7f18249159e0f145be83f11e0e377474c85911c66192457c85b9034a448257ec4070b2e4232725c63d005e00a43238e4b0c7132c673a8f06966b2cd464550fb8c7e05ac09290fa9b273abc32882d51b263a5260cc5970c8e163c1e283c11966364460c8b8896fb3e940c94aeb82d6312270dc63d10a6386c5754b7f8c9e2dfc5be85c919612e063208d89208a402c2128f069c3736247fb864f1a723abc0638e95185e386c7a98c790c7e17546dc8e97210e34bc7e18cb31956321c5ef4e1b9a7236247fb80c71c363a546178b81222e3f9479d8afd0c8e261c0178ace9703193c5c18b8116f62e547ca4acf8c82101c3278bdd159e192426890ef0b792b3e3208eaf14e6299c6c48ff7018e386c813887f127e101c3278acf1c1a0f048038ffd1e0e2fcc03080630fba16445c388c71e9e16e4470846915e61ea48424afd880e193c2cb84d50b712bae6c48aea9eff3dfc57e8afa95d7031c0c98e95185e3cb25eec3bb17b93a6674c8aea9a7f05b41518d3e9d5f3abc3274dbb90fe336a7ddcbdd223537e620b8c8a9b97174c31a4c5f98be18ea73ccebf095533660b682d5033130fe16c8ca0988f311c832887096072c0c1d1863aa11731748664dffa19e3122671cce30ca133966ea904918722f64618885b10ee41446728c4711a6394c6ff8c45119e3a047338b772116235c72f8e65179e30fc72d8cd91cf13a2e25c85cf1d153a560638c48993334c464c4edd8a2638ba5c3c45f170d39d61e283bb19663f1266bc6510522335a5eacbd520a233a47018e7d1ce9382e08f81790331436686c8c4998920672720ce410c794366744861c96cf2d9c6a34c359b22125431f4e1b9b26065a688cca31dc131267fb8196a1c333248704dd7882a375a5efcd5517bd3fde31e8ff7031a3afc2038c49160618ec1f883f91f4a344417f864920f6386c30e8b9d160618ec8598647186a2a542228e57169a32c261acb030c760e8c83d863901d23e746fd4e1b8b8a193a80ecd31087d31263288ff7031e060c0c68ebf080e3124327901d1c36341c655864919f230d486c8e170c76447c7058edd1d29386e7fb818d1d7e386c1d18d2f17362fcc1948d3118c6349c62986471b9637e270dcd2f1fee3afc203863b1c36342c70b8444a03b3fdc75f8407203a34bc2dc85911c2e342c222501d9fee063475f8407203a18fc24a85b90b7a164476b8e171f754076203901d0c7636ec77a8c292186352c3234c29880e407431d8407185216e47fe85910c72343470bc3f90b7a436470b4c2999f2192420383f90b7216f486c8c290b222e647944c29880e3e942dc90c31ffa3e6c7e190150c8d407680e85b90b7a4364861859117323c1c3238ba70c822d341548e0b1a9630a46c69119088d3126624864e9a972fcc6988e3e9a0f341c3284c499fee312431d840707e20bfc31c8ff7189218ec2038ebf031a063c1f882ff17d236ec1d184d50c8e134432484db0ca2060c0d1802d1a963fd482382930d3e3c5c7038bed1ac22fcc5cc85b1173632ac24a8ef50c7e36447818d4f161a331c72b8ed4961b2fcc26a8647005a2b94586906717422e947a78ad5176e350c5d385131df13c0e24a8f0318253c5e323802d0ca2101c074810102122ac465d8b0d182632ac6978f1720e1304e24a8ef518263da42234d4b89aa191c01684d10c92068c17f8be9080e36ec26d86511c4e352c1278f6917363adc24a8ef71bca3c540808d0502122ac45538c129e2b18fc323802d03462fb476f90171742364456e8f15157e3c4a6f2c63f0c8e00b40d182ff17d23e2c6f28e8d02122ac46778aa7961a32ea7b4cbf31a623da47514ff7831e060c0c68ebf080e0f147fb864f078218f431c8121023e2a9c86186471be23f34268864920763cb479c90a11df2318c2ad90f91661428631e83c10c72191c01683c51b1e31ac2df8bc31966364424a863e9e7318e432384d10c92068c26d863d005a194414082931e722c048878cc315ba32ec65f8da7152e125477a90a115462a4c56186530c7e2e846768081155537c61e0863907760f0c5f48df118ca136c6b34c6597d218f41e086390c9e430c323802d07760f0c32883c5060e192469581a305220a4c68d8d618b7e37346b08cb29abb0c1c3248be90c7216fc6e68d5d1966191c69681a318c92a9e31e83c10c9e3fdc32883c5031a101c8618647154e) (ReplayFast.packedGroup 6 0x42ea7d5c64714e6194432489b320323eaa74fc403127e241c429863d1e76370c3209065189621d47f58dd52092211c42d8c4711b236e44708e5f1cee2f3c61b8e55178a21c46c087a91fca2f648288c4511aa394c7008b771302398c6748fa914ce294c7ac8a25080e3a7c63a8aa10c8e3334878864913662cbc57f90191f56337473d8e8111a221fc7014b2f8c7a214c79d88c710fe2f226c0c64f222e11a46a38c910b6e360431085689f8736fc2c88fc31db241361e28b26a22336e431f4b3b880e100c0cd8c2f0c9e141c59d864102d618fc2ea8c791d2e444259dc64f0a0e100c2038b3b0c7e44442ea845f1d2d2cee31e850d0c8e00bc59d8c6317e6141c27e904d165e0f1464284410bce104c8214b358ca218f4201840722060b54327819b185e2cd431f816b0c82321c5ae84fd0a1a2cec63185e10bd6410c323814f082634148184c87a2060b5432784070806066c617863f02d619042e485cb190e1b0c8438e911b8216cc304860b0c5a15247c44c878b9617243208c2f0ba2174c7738c870c163c32643c5d30ba219045d185c908263b9a59ac4070806193c0cd85d5166a05440a984070c7a193c8158b3b210d2cd63289103080e100c0cd8c2f05aa193c2ea863d080e117c2e485cb2222300c6df8fc3205616dc59a8ed9190e2ab47d9842d01d62f0c70a8ba4a223117c2ea863d080e13f42868b3b18c6444432380851a0a3c447654b3588be17542038dbf0b66418459a8b0a97ab433c3274eaf9d5e2f5457e4b4b96964392720ce4115f92a5654a8afc99cb3abc6724d11969634426aecd5d15f9439e5a590e698bf2d2c62f508ba1162bf2636cc6d15f9377617f8afca19b433457e4aa195422bf25bec53915f9389e7138afca09b2d2c8264ebb9d762bf2730cb4b1cc12c7658e8afca0ff2d2c83f4acf9696439a7c6cb4b1f19301e6038afc9ecb2d2c7b24f5d9eba2bf2738ce7115f941b68368afc9b5336a457e4b4396862bf2708ce1115f93e065a58f809b03360457e4e139696384a806d00d15f93e667cc8afc984b2d2c6124bc99d5e2f2457e4b9f95fa3abc5cf4ec19d822bf261dcc3b15f93e6e7cd8afca0a33abc8284c319d5e30c2824ceaf209130ce7578c329b5736ac57e4f8b9f162bf2878cb4b21e12fe65fc8afc9faf3f5c57e50f5a1ea2bf271ece3d15f9438e8718afca14b2d2c8524ee79dce2bf270cce1915f93d565a58f54966f2d2c59b4f4996963d2282ed05d15f935e66bc8afc99cf2d2c6734fc996963f227c4cf8915f93ace5a58eb29fd73fac57e4fe39f362bf27fdcb4b1ff52eee5dd8afc9ffb3ff457e4f5f9ebe2bf27bdcf7b15f93d167a28afc9eeb3dd457e4e239696388a715ce2b15f934b66968afc9c0b381457e4bab97562bf2694cb4b1a51346668c8afc9a1f343c57e4d1d9696347268acb4b1a29344e6898afc99c3338457e4cd596963352666cccd15f9386e17e8afc9c630be457e4ee196963b8264ecc9d15f93b1e5a58ec69c5b0c1c57e4c7598ea2bf2803c53f15f932c62998afc9edb14ac57e4e4b8a6e2bf2587c53915f92e061808afc96570bfc57e4b41870a2bf2577c33d15f934e635e8afca22f0e7c57e4f3587462bf269bc37f15f942361bd8afc9a9b0ca457e4ceb86462bf26efc32d15f933e619b8afc95730d9457e4fc786be2bf2791c36115f930261b58afc9e830ddc57e4d3b86ce2bf271cc36315f9356e5a58d5a9d6b2d2c75a4d8d96963aca854c35d15f931c66388afc9ff32d2c7fc4ea79a322bf25cdcafd060e0fc2809cafd17d20c1c8094c45988a41946744bd7a19e193a83dc29317493cb6796865120f61714327507b9e5a194483d8bd71e5b2bf41ce8f2d1736124432084950c7e3a9c69890a91b1a193c2898e9116fe100c0c4911f15fa18f41ce8f2d17363a9c7fb864f0a2640bc323802f080638e46df8d3b1ffa18e271cc64f0a263b5431585bea1533a9c327851316fe100c7fb83c5077618f468d8f3d0b7d2e6e5a58afd1a620e745cd90f10c912e6e57e8ea7073a193c5cd83c10c7218f40148f2d08060f147fb8ed91b7e42a45e18ef7052231ac7cb8e391b9942a657e839d0c9e2e6c1e086390c7a00a41e28ff71db2302c79690a90a2e191c1408c34a1532bf4753839d17360f0431c863d00520f147fb8ed91b7e302c79690a91e82302465e849505263c8a854cb4b15fa2e6c1e2864f1d4e3fdc698839d1992438c85482ff0c72100c87083070c7a3f1c32480290a26191c77c81a318d63b7c5e18ab89737100c57e8ea71a622e6c3278ff7073a12ac6178cf90c9218f46ef8dbf0b1e16447fe83f91e0e18e472880291a76341c85685c5089134ee77b84951a7618fa6efcafd16963a9c1ce84ab0c9e3fdc69885bf0b72377c60485c519d6142c2818d4d0891377e57e8ffd0c720fe431e8cf90c922e6c55284471f36341c77b84950c7e377c26a8646954b2d343158aa49e0b3c143204e958a1a193a5b4cb4b16d13e865a58fa09f3f0b640668c489c432bf45a5853709a238827d0c4d11f4136260668c489b272bf45ab8b5919c13abe5a587da95fb18ec5a5cb4b15fa3abc328864f1b2618fc2ea8e971b123e7c74a8c2f211a34dc79a83bb1acd42366c48e95185e3abc328864f0c7a3e7c62e908d0c8e00bc57e8d930c7e175474b91171a7242446618c871a36))) (q (ReplayFast.packedGroup 6 0x316a827d0df087a360421a864f0b8a194431e90f10c9235048758d8d1eda356c80c8b2d080a2cd40c284070b961724216904f1cae178427e8b690ab63d5c2e08f2521523c8c5db8e871ebe18fc1e68ec89ebf18f40178f5f05520a9c7468edb02820262827d0df087a360421a864f0b8a194431e90f10c9243ac6c68f6d1ab62cb459a81850b963b54601904f0ba618fc87d82a91ebd360686f843d086a193c2e28651087636046f090df087a43c4324864f08760fc455485970c8e43ac31e4aa98c9e10d421d843d21be171432883f1165618e482a8be921e219246978d071b02172476a8d4f155219041548c0321f6425c7f04d81a1be10f487886490c9e10ec286864707e243ac31e4de1a05e191c87886490c7a43ac1f84ef998ea193c5d18d191916174c31685b11da92c8e86f84350c9e171432885c9087a10b421d8d2f05b243847cf80cd18be32ac6178b3507f22c8c77c900b02d63cac6468bde964717a457985b89a83193c28990df086a193c2e286511a822c8c617843b087a17242e58de11daa36046c490df086a193c2e286511a823cb45918c2f087610f42e485cb1bc23b546c08199080e163c86f843d0876193c2e485cb0b8a19448618b1b0c8d360616c8e91205e191c58dc63d21e2192480c8c2f165a43ac6ad8b1b07f636047288641024a3b0258dc63d080e16dc8158c8f164e3a9c6c8813715722c6a875cb2b0c72019c0748f8a9a83378421a8ed50c9e171432885cb0b92437c21e842d087618fc6a082d9205e191c8788c750c9218f4017909f203243ac8158cb3080e03a46f583f09a83350431f8de1086a3b5486f8b23185e193c2e285cb0b9210f4216843b1a5e444462f849f09421944796863f0332101c2cb863d0c8e00bc766834706820d146da8b3721ce31d47188e1b165619248708d2d18da3a1c7f182911ab93b36203835b1d9a2c841f88ed71fd2344a6a0c63f164612643204de18c9e37842ea863e9bc3193c2ef8b230b9617242168de1172717442e98ee69bc311346a78c2f024a18ac79b8f590b7d2c8e86f84350c9e171432885c9087a10b46978b231bc219045c98d4f0bc2175431f81251a8243a4748902f0c8e43c43248f37165a43040438f5905523aac0a350e98c9e37843208b930baa18fc6a78b23024a3cb479b8f529727193c2898b931a5e10f486f8de10c8210d432785c50ca243a4888863316461724216843b1daa32048708cab054e368c2d883f91f9a3c2c7168f4b0c91320621a8ed5172634bc21e90df1bc2190432785c50ca243a4888863116463cb42e58c7521e215243248c810332341c20382a71e97165c31e8647203200bc7f18fb6a1d32e4c6f0864121be10d432785c50ca2172c2e4843d085a10ec16c82d50c6218cc878851318ea15242d486491daa40bc6408dc10c8e18f480c802f1fc632cc87482a71e952e4e6f086411646437c21a864f0b8a19442e585c9087a10b421d8d2f1aaa317c16c82d521e2144c63a86491daa3a448178dbf1726191c31e8125005e374c7288d111992329c1489047160934466888cd31ebd317e3288d2f18bd378686f84350c9e17142e585c9087a10b421d8d2f1bc23ba47b34c5fa1a239743248e2d1b193ba632785131dd23b54240847f18be18f431c80e9208e3cf27b3c64f1ece3b545c6858f20152e368888633171a325c7bd848c9ecf140c7028d5b091a0fac62e8c969bc3193c2f085df1bc23d9c2e885d3192e38142464f678ca234bc6aa848108fe3d9c7708d1d18be40bc6028cc90c9218e4323863f194e0a4c14890470c7a03a457d4de18c9e34bc7748ccf201617647024f679a5e39748228fc921c23d9a591d0df086a193c2e285cb0b9210f4216843b1a5e2c8c2f08de11e563ba26f0c64f1bc2190470e86291b8d37863278de11ab612341f58aa89bc3174c7024b23a1be10d432785c50b96172421e842d087634bc59186411bc205d47748ccf201618cc7028b8d20593ba632086511aaa3ba471c8e0508fa140c6d58d8d1e8e38b416c8d070c9136ae7a083f29dd319046ad8ee907d6317464b4de18c8218fc6f08db5068e36ac5b78fc89647437c21a864f0b9610f4216816d02d618fc6f08b23068636d41a38c83166e38c470d8e869d3f0b643278edd9c963b72863cf5d1dd92cee32890451a5e10f486f91110c8210b46678b3b218d36066ad847107f5444668490f10c912cee32785cb1c0a176421a858f18b7193c7ba8ed4a2070b540ba8c489fb33f6421f4bd597aa3124587861d0bfa17ec8818f591da137ae59586389da318fc63d845f0c82102476884491c82333472b85dd1bd53b4631f845f185e3b4462d8c6a9d570f147a55103961e440c86ccbd521b1440e2e2864e99a7445c5ab8cd29eb33d648818eab17a93d663288f5905b2440a7acd103144a2cd4539865110a618f4201893f080e0b545298a671eb23ea40cd8c2f1676444479d816b1b7236043d48e9f1a722ecc7e188c710fe2f225d9c64f0b2e2eca7e1cb350ca20b545398a671676101c201863d033630bc888816b0c82360474f8d391f8624fc48388531e76370c8328c4b10ea3fac6ea9049108e216c62388d91b72238472f8e77179e30dc72a8bc510e21ea47f28bd920a2311446a8e531c022ddc4c08e6319d2191c57f8fab10fe3ed27e1cf950c9e101c71684d11f86) (q (ReplayFast.packedGroup 6 0x194416c864f21c22b3c65e86491626144c1498fb71a8d31ee7e48651163a30fa6dbcfc90ca22c740668c3f080e18f486f8db69f932c7486f8fc9019a18f45fc8c3f080e36de6a48ffd1b6d3f2686f8bd71f92033c62480cf0c9e2c7486f8c7b0c82064c2038bdd1c3235041f8863f1a6e436270cc40718f630bc86f8427078638648698ed11d1205d478c4fc9a1be2f5c3278fc9084e3dc46178c7b21a631ac3208d310c9e437c5fc8f1f1a16142c2818e5c9ee3437c7cf8bf89f9334c432790df1f9230bc63d86411a8218fc74481750c3a3dc48038e129f93437c7cf8bf89cbb384c72e8fc8972721d466d4b7196e2356a679c5d319e62e4a762c4b31c65436e20384030325308607b8fda9cc7398c61090db12fd2fee7028d5a9f1b3dd47c690751fa218e27dccfb91fca18fa634c58f18d216fa626cc4d07e93aee2b685491d7610fc2238ee10b962cf47a34e11880e38443248fcd9c5a13447e64e118b2e191c6df84071c2238b47fe8fcd0c72136c5fd4e119b7e165c7ee86470b1e38446978ec50b2226cc6428ba720c62edc59986411afa18fc82c82971aee3fdc57381b9174a0a447e7809908ca17546484d779b7e165c7ee83c51aee32cc1488d5e9fef3fdc49f8c85166624246be88df1a5e3b14758887f0b22163c7a1885320c635e46ea9049108e216c4388cfd119e3a0473d8cdd1b8621d466d88d31ca638045bb863f20b2299c2cb864721d60a5c4c38be711ae2f947358e69178a39dc5e78c210c822e9c5db89b31b7e3f747088a73080e0fdc5a68b49169e0f6c7d5816d1b3e44345f980671a8a35aa7d5cff7127e242446f8eb110fe16442c78f4310a635e46ea9049108e216c4388cfd119e3a0473d8cdd1b8621d466d88d31ca638045bb8a67052e165c4c38be711ae2f947358e69178a39dc5e78c210c8229cc6978f9f144a3eac82b812d16fa335c5d04d7d9a5e3b146428b330c8216442c78ba7176e36fc2cb8fdd0c8e047c0908e111fee3d4c0b580c51afa3a3412382a91aae2c041488d91174a32cc6e883c501563bac1ed90469afb34bc7628c85166619040b5859120c6163c5d389b31b7e165c7ee86471c22101c6be829721d604945a2863920020fdc1ed8dd3056a43547e78e4d013135f66359047203a2d346be90eca03b11a480e505988be41627e7c2970b2e261c7fb893f1d6221fc2c8858f1e862f9c46b8be510a6370c43a8cdb11a639ac7348bc5121239dc5e78c210c822edc3238bf300ce04e409f86391f9e32cc6158b1120922e9442382a71f7e216c6ab8c1b10e2091c1258cfd1c4a28944678fd315c22b94736897f142e38044c98b77135225ec742898f134a3a0c6138a2717ea2cd40b690ab16320b4a6cfcc2f02fe05ac7958d9f012935de6df85971fba191c2c783c5200232cc31c8b110346019c5d28d1f1d420a9c0ef8d56966716442c78ba7080e2f72642cdbf0b2e191c2c88407170a3ff431c81a31a3e136c6b34b7d826a04ac6af8cb2a0af237c31f8a67121242ac86e902720ae39343d48fa9173d38466978591080e18f42c78e110c922df430e8c850c7243345ce8b32990b18742cb86470b1e36fc0d18c851a3e2f5426d80cf0b7a159c2b58f551aee2e5c2f6850716e643ac7f74e119c222d0c8938e2a9d8b19445be8ec49c3b30bc70e8fd6a17b033c5754d418812350485e4cad805232b284cc64f0b1e426273cc41318492d1603380e91a16051a86ac63f054e0aa486a4ff99ff218e258ec403163a2d147fb8e790776418468d8dcc9cf339e46c58ebf1fee100c58e8b451bba3ff431c83f91e9e111c6eb8e1708da1354323802b0c7a193c2e28651154a16fc6e68f05186a323a7a7c40307e23d3c79a8b1d1e6219247fe863d16822d8c6a68bf308063cd473c8d2f0c7200a432785c521863a3c323901301ce3d1c72b85e918c616e40c88bfd1a0e3bdc7894f4f8806193c5798f4e9e6338b479890f09e9f3ff431c90c31f9a16e47168dbf190a19225a2c5c90c9d321632381a3005607dc1168d1e963b18f458e8ebf0c9e14346934b1d8c9e100c7fe86390c8e00b46ee8ebf1fee2c745f98c85168a3d3c76c8d1b1b992c7632384031cf2362c75f8ff7163a3ff431c802d1bba2e441e280e707f23d6c2228dd71e0a3c4c61ac0ef186a33ea5c8c4031d7e3fdc7fe901307e241846478b909bbb100c7fe86391d7e437c31e8fe300ce37747fb86471bd2404c6df8b919b9a35445c88d8e9bbb193c28685971a8d2cd659a8a67204d2cd66978a7314e20af43278b351bba3d947848c2f1d7e2c0c69a4b35880e422c2fd8b7d0c393c260c98ddd019e2c3c6c64e7988063cd473c4ed58c9e177427e8ed49ff7156c7fd4cab995631bc7844d819c860fe286fc42d087a437c21a864f0b9217146c0840708062cd462f8199185e2cec323850d1f0e165c76a8f2b1722402a59dd0df087a43c43248b3b0c7a43ac6ad4b3ba1be10d432785c51b02100c2038b35033230bc21e8c5f21e219242e585c9085a18f48758d8d19923db459d8f8516da2d5c0b5900c966b437c21a864f0b8a19446c08b35080e10f459190f10c92172421d81850c7a40bc32390eb209e356c6df85e90b6e163c64790891d4e2c9c09b8e5115723bb2817ce95205d413e86f84350c9e18f421e90f10c92172c2e4842d21d6356c82786411726) (ReplayFast.packedGroup 6 0xf0c5798d6698a318f472b8c0718a23ffc31f90b91ead35260668f591a9218f454a83c31dfe3ae46938bb31b7e3d12647cf2b189143de59590f69eeb2cac5d94eb59a36343c58e8dbf210e36fc2e0855b0abe3ad47fd8f7519b219027aac63d0baa174431f8ba719362f0c7898f870c8d3e7669890a49c97144c28686470c7a00bc2688e4b1f3a3d527c6cec71f193e765f585631f393d567168f55019e3d647e64f939fca3e4c31f4ffb8aa6156c75a8ffb21722de47bb4baf975e41ac31f4baf8812110c5d790b30c8d2ebe5f9863d07820f0c1e29013175e101c6478d4716ce3dd46318e3d20e92ebe6bd8bb3992e0fd257acb0f15e939fe73f8d3917653e867168fa09b972e8c6458dcaa05f39fc361902e95f335346668f572229339e5958ce69dbb445c76e4e2f9c9638ba875ce2d21d61922634c40718d22e246bf507b854242bc83d82cca0d741ac0668af905aa42e43278baf1b52165c578850d09aa36142b48b6b199a30345d14baf85aa0f141dd83c315f2193c85c8647175e362420383ef0b6e3dfc5e18ba71ff6421c2ec8ccd181a36346588ba29b132ebc1dd83c31b121924835864f198e2ff48294ffb9ff63d5a829cd1b0b7d2ff626d863d05aa05d41e086390c8e068c06280cb00520f146df8c8f0b1e32cc5fe8cbb023e31ac07c80931786414c60c86530c822b1456382a305a5331e5d783c50c8e429c0ba863d07860f0431c8d890c922be4835864f005242e46a7829d198e421c6df858f19662ff4635814d01262f0c7c58c1921920fd2663c6390c92068c06280291cae13f4283855b17fa331c6668d8d1dc234541408be91eba19047f08edf0546438c5478b16975f18f45d78e20981b101c1f78c9d1ab638e43204e218b7a17046df9106975f0f0c1dd8d1aa0d72c747f64be38b1e2e22578c4d50c9e165c2dc4af9963a033c7f64ea597d219241238ac90c72068c26d8e27162a3a941498ba503ae2be40e88af117c641ac5d74d89963a36240678fec9b130b540ba8e2d1b1238826b2c64909b6359458a82931b21438e12390e318193616327850d210d420e03b80c5012d42e632790b9019a420c687510ba21618f25dec63d0052326a841d0832171343e6878650a17342e469d8bbd1eda361466786391de2191c3278bbd217234ec7b68d850c7a333c31c8cad16a22d646458cf6999f33e4667508396a22d646458f6d217234ec841864916aa033c83a9009184a34a42b68ba917d2191c5f986391cae093c0d78f0f0056405455990b0a17319040b58b1d217218e467c8b2b16e2033c0cd840707820fc285cd0b919f22cac5b886411e4e05ac5a88b591f3e37fc6458f6d170142e63208f2702d63e7c7b68dff2172151c5c050b98c8205ac7938f9f1bfe3db485c8b1d0c9e420c3248bbd16a22d647448e570a1a366c32380cb0346322c2b584db1a3e33145848a9b054e3aa45f980691ab2020c7708ae51d823c4c31e4ec18c8205ac0988ec1156a057a754c641054e420c32481a3177a2d445aa80991d1a093c7878ea9174a0ab415a81310332369c6958a9715862fa46f38eb51582431a54dc64f0c8205ac7938f9f1d12143472b90830c92191c0d190b91eda2d445ac8c8b0ad6136c68f8cc516122ef46ff8d9b018a2a6c04c8e8d00f2093c7878b17181241d45f49013155e35b258bc64115763bac5d28117162d2a6e84186490c9e19040b58f271f3e3a242868647034642e472b8f6d16a22d64645856b09b633145de8dff1b3603140658b5517e63e746ac8b711dc206cc5f48f5d1a7a3bac0998c1d078a0fbc1e18edf0c7a2a6c6ba8e749d1319040b58f271f3e31d26ffcee50c9d2dc65b88d8ca17300a431e50b19ada136c2b54d6d998a2c546b64b81977a033c5c08647216242e26c2cd31222e3b82793c64f0ca217145fc5009819e143463a4cf78a1a13542b74ee58a26445c63a50398ba216a431a4ba996a22d646458f6d1a762ef45aa8c75184a34a45d48e570a262fcc31c8647005640e281fc499207d2e0674a84d50add333e5958ec6993b2c740b58198a19f0b543278a67204e29cc2e290ce9d8f34ec7635083a10605ac3208d3b16aa2d6464e8ccf1c5a3b1a667ce2d210630bc5aa86410c1634c469d8ccf084610742148b810c723b945a68b59193a2ef483a8cf72012191c778c02b217342e477850098c9e40247938d849a1f17145fc5083a10636246878dfea107420c58e8e89019e066c2038fcca1072fe432885c50c9d38fe0158e3f00ae01a48414e9fa22e3a7a5c0cb5516b2327469d8b8119f23b1a744c2d91bff2d545ac8c9d16a2134460f4a9199f22a425ebd0df118d30fe6aa8d069f93193c7e4845f0c7e10c421090df187e033458e8bd71bfe3d4c6508c2f1d1219042038ccf07e23d0457a4c3f8c9e3f24066845f0c7e18f42188b1d0ca20b6461f8f53080e19047cd8b9b18ba3ff41fc8fa50c92325c31c85911c66019c014906e9f933f243288f9f21be36dc31e8c7b1e36191c2038ffd0c7200b47f1864f185e2f740b68f2b02d6354464f8e970c7e4254659850b217d2f766178fc90ca2342c16c8c7b080e36dc32790df0c822f74780863f1a8210246bd83c318d632ac8628eac9e03190463d8c2f21be36dc31e8f1b0c8e101c7e486511a160b647fe8639005a3f8c69890951e0232ac6aa900d222e)))) (q (q (ReplayFast.packedGroup 6 0x3d5c59e850d0c8e18f47fd8f6b183a3fe41f78dcc95e718f48758c67019e2fea647cdb91cae193c0668c8f0c822bcc2c785ed18ce3142579cc8f0c82193c0668db91cae2bbc57985c10b4e16a46338c5118d6117c60e863f082642e47ab4c678c7a319c7ac8f750c71323e3278bf905b203346478f5315b6191a7a9cb1d0c9e2fe416c80cd1ea618fc0c990db15de2bcc7bc8d67170a313c749908b0c7136e63278aef17f218f46dc8f870c8e3e4463c80cf21e219245e490eb1ed62cb480c8d5b19622eec5fd8e391afe307c5f1c5b717c52eee31f864102d604945dd90d51a792f265778c79019e43c47c88a250c7a193c7c38db911c218fc7d4887f17f21ea44638bc902d63f945df83c30b22307485a8ed31afe353c6b48c551b2239641538bad121242b47778d80975b11ec2098f809fcb3304327887f10a618f46dc863f1e76370c84987a91fca2eb4824884710b621dc66d88d9186e238472f8e69178a231c5c98bcf1cc63e445128fa9179205ac4698e5315de31e406790f11366192406580c51f0e261c3238f9514ce3d0c4388cfd119e3a047338b771fe631047cc8feb15ea41a464b8bd914e6346c5d39051204e2f0c3048ec31de62f0466e897112de3f9c0e081b713363f6c0ee811f01ee3dfc81583c51da6353c6b94f998c9e3e547a18db90c7e21fc7c88a251f52231c5e4816b17f22bbc63c80cf21e218f47c38fe51e76238453387a912123e646bf8eef1f9a136c72d902714e62c3c630861c9cb7330442987a9175a4124423885b1e8621c467e88cf1d0239ec66e8dc310ee336c4698e531cce2ddc84988d9186e397c7348bc517262f3c73186490c7a191c0178b9f1cb608ac0cf90911a3d3bbe66088530c7a3cec6e18fe5175a4124423885b10ee336c4698e5310e233f44678e811cce2ddc73d8cdd12fa3bbc84988d9186e397c7348bc517262f3c7318ff3188226cc4c386472172101c6d190cf173e3bec72d909b17723abc7bf8f3317462ac45e84f999982193c6dc88e1118e21fc429863d0c7e3cec3d48fe5175a4124423885b1f2a3d0c4388cfd119e3a044848e7b19ba370c43b8cdb11a6394c7338b772126236461b8e5f1cd22f145c98bcf1cc63e445128fa9179205ac5fc8aef18f2033c87880cb018a3e1c323802f1b7e3e642038da31ea233fc61090ce9f3333046df89090c9e3e547a18db90c7e21fc7c88a251f52231c5e4816b15de31e406790f10c9218f47c38647005e3f9479d88e114ce1ea44298fcd09b63ff431c81a31ac62b741158b9f204e29cc587861d1dc235542fd8f9918d642d27e6cd67183e0eec732c417183931e658e8cc11f22289431e864f1f0e191c017887f10a636e431f8f3b1b86424c3d48fe5175a4124423885b10ee336c46c8c3711c2397c7348bc51f523e545fc8c790b223d0c4388cfd11aa394c7328bcf1cc643dc4638bc9119e05ac7a98e811eb2066c8678e671f9a048408f8b771d4a24245cf8e7b045633748418dbd1fb53a96327859115de2fe48348f751e0e2e246b38639078a3bc48538ea4a1ef18f48758f59168a2ecc3204b458c7a43ac31f8125168a18e41e083f098f318f43278f870c8e351c63c843121d63d641f84c798c9e3b4c6a78d7f1a8e3e44512863d15de3e1c3238db90c7e3cec4708fa910fe3e545fc8853118e2f2463c8c8f1eb2433c5fb89b321ee3d0c564890920d23f12564ccc10f523f945d69049108e216c4388cfd119e3a0432390b9173e39ec5dc8ac9045633747308ba2a1ef193c7ac863f15de18f45df83c321ee0fe460e90b50c7211e462a8ef11c8643727c8cb1d198218f43278aef1f0e191c017887f10a636e431f8f3b1b86424c3d48fe5175a4124423885b10ee336c46c8c3711c2397c7348bc52172299c5fc80cd1f223f2416c8af3045a2e4c4698f53012e2f3c7298641120e3cfc7318e011fd6419454a8af520d233745bb8bd9032a324c5398eef1fe641446df9027135631046748ed31e4a380c6b78e7d177232c47458e731d1a2f1c5684f879f2a2fe42cb8adb1f0e18ac30f85a718d639fc0668fc905b2323c6b78be11e4133e606680cf0c7a2c3c7b5504da09a406a7bad0f71ee943d62c78fae95df2fcc3278bf90c7a2bbc87a8cf9019a3f2416c8c0717d6395c32385971da6323c6b74cf98c9e33e431c863d21ea2fcc6d9845f207a36e471b8f6d1cae315c6df8d631ce136ce5778d4d0c9e18fc85c8f5715f236cc2178b419e8e033c8468f5907e13d1e6a68aef183e3d1c2db8b4107e12f26660863d0c7e3cec53387a910a619045e48af51bf940f622f8d4d207a33325c9d09311ae397c73b8e651212394c8328b9311a540de73b8e651212419481b4c4f88160eec2204c3d893230f27c8cfc9118d2b464d9864915922b447c88c4ea06f21c481b4cc1963a24fa81bce6d206e233a81fd0b90a8e182c81f863e9ff3395c2ad910f1ff1307e68c8f570a0e3db460f4d6f8c8217542e9863f217233cc5d18ccd078635ba6b1cd6319813dae6c68f6b21d6191a5d7c45f175d3a865f48639078a41547504cfb8c82402c64b8427208d324e6498cfa9d8b18b42378dca9f7742e431f4c93829e025a5d7cbaf19253de620385910b712a562038a951ef2301c57990691ace16442dc4f79845a191c2cb8f79199a30742098fbb1d8a2e8a54ac4070776) (q (ReplayFast.packedGroup 6 0x396a7e0c2d90c9e40bc32385c921be101c7ac863d1f8200bc5488d930c720f141dd901b1db2346c7aa90869b2731d43278c1d16822be27bfc5c921be10a42128f7e9f830b64596864f0b96172416a841f084a10a486f80cf031640bc75d8c750c8e33246548d551f8219041538d931eff0fc47138fcc9b2731d42e584250852107c86f8dc31b262cf431f8d5b1efe2cac31c8bbd2215370e60f85b51b953f0620884131a36372a596c64f0b8a29cc20f8e910b923d0c2e582d505b2109421490df17ae375c1578b2d223e3d6431e80cf030a43c48178ebb18ea19244d98647130e0a4c148802f1f063f046e18411082639e468d8c8b0ba63b126e1ccc114ce21fc5f388d717ca214c6e1887519b6234c7358e69178a18f44848dd31cee407c5e783f31cc62cac7a086390f863754824884710b621c467e88cf1cda38045bb8e811cf6337488680e7156e302a7e0c8e11f82103477c511f9e0e0fe488f8641169a346c7b78ba6965b101c0c0911ea1d7307c2a385b50c6d317e3088c5e9b2f36e42348d9721d62cb43208bf91f9235225fccb1d1982365c8758b2d120e36e45fc8bbb220640cc470887f0c8241944298feb1baa412461c887519b618f479d884710b621c467e88d51ca638045bb8be7186e236472a8bc51cbe39dc5e78e631eb23e547ba8639189205cc85c8193023e04846178a67144a3b745ea8e7f222e3ea432489b314e6191c4c38aa1204e00b48368c3f203a41a480c846916fe39d46b38d1b1f02314c64b8ded01fa13642668bb11f8e2ca261fcb1d17f2365c5ea8db91dba19248758b2d1f2a3124617819308d2342c5bf8c3f19f52eee6dc90eb206618fa596cdb915d640cc31f50eb8a2636e2681cb1d1a0540ce2329032a03311a47ff4d97819a365a78dcdb91dba192428980cf17f218f478d8d47193e191c80c90eb214a356c6588b2d177638145f18b6b0ad143ae6dc863d1e3643ac3234d979b72144c31e84691e36351c64f8d970c8e36fc01785d51966326480e8dd7078a3b640bf8f36996736e42898469193e174c2ea8f1b0c8e34c476e8649019e2fe431e901919663e746ad8cb11c0a2cb45dd4cb39b723b74324863d08d23c6c3238bf92032342c2898c9f0baa18fc0178d471b7e2fa4595863901d23b646598dfb02fe3644038813b215e43f26dccb1d0c9e2fe46dc82d51c962bbc31e8e0b171e18fc7ec905d175e117c1e283c30c72190460784430052340c1518d3f1b46033c06280cb215a2a7c87890b30c9235ec32390591ca2068c5e183f517d23a8476f8093157a3c4c65c8d1e971f2c743278bf91b720b5431e8e0b1c962bbc8818175019e031406581991b4643c483586491fb230746eb83f117d22cac31c8b8f0052165c3238e8d03463e2c0808c111a2e0a6c04180791562354c7514f8b963a0b5459586390b2e191c0d1863d02ea06645f48e8d0052440c7c58cb3214e2fb47f0809301e63e9c708907a971f2c743278bf91b720b545778e4b0c7a440c06781751b4641ac60e83f1165618e45f48dd71fb243c43248199171e191c0d185b909b63a346b28b151822345c14d808315623e2a746c639034600bc0ba824f048e3e9c7468f7317d92e3e26a85b89c97193c5fc8db905aa392c5c786470b2e3ebc31f81751b46430a5c7cb1d0c9e2fe46dc8b8f0c820a8c16a8aef1a0633e47258d01019e38bc3248d0b1a0d2e3e58e863d0c9e2fe46dc82d521d6392c5778b8f18ce2e247d78ed317ee18fc6a786491fda05d4810901919f2022c65b8cd719dd2e2631e90eb0b1e2e225c7cb1d0c9e392c5fc8db905aa101c5c7863f1f5e16442c7904c98cf2c743278bf91b720b54577863d21d6319c0678d8d1962356c7028e4b21ea18fc6348b8ea1eb193c31e90eb1c963ebc2c78b8898cf2c743278e4b17f236e47f68c6721ea18fa725c64f17f236e45778e5705aa18f4286850709fa392c3238649005e43ac5968bab080e3e346648d39161e156c5fd864118e638442dc4f8d963a1434323863d05aa392c3249019165a43ac01784fd0a0e395c7c686411a0605b415180cf19f23b846838f5d1a7a3bac55d812d027204d404c8ae31742335c7898ba51fba2c446614ae395c62ba457382d3160e305a5d5cb1d05aa33645d58bfb0c8136e66608db90c9e2bbc533863d0f52214c6478a251f52143428384fd0c8e30ec0178dd5209230e47e890f115e6231c5f2887f2126235c81c8d5b1dc22cac7b68b0f0ab618e47ab8fb914e62f648138c3110b621dc6dd88d31cd640dc7348bcf178a398c7108fd9087e307431f88e10bda2cfc20b8f3b0b822a6468d8ce51ef23dfc6f18c9b1e253886710863ca0732bcc7e8864f15de36e464790390a1a191c31e8f6b0ab63fe46c68e37078631ac1f78bc3212138de7ec8c1d0c7e2cf47f8d0b91ead3dae31e8c1f167a3074710c3c31c420eec68d4af395de323c7e890f10c92193c5fc8db92072143432384fd0a0e395c31e90eb15e62cb480c8d5b17763dac7f8845f1c6d3fc62c885b31fe13dae3278c8f1fa218f45778f6b1b72143432384fd21d6156c71185c10bda38842244fd19b72033c2af8f590b7a193c0678f59191e36e42af8aef2072169c7e88c6b087e17b42dc4fd1819e193c6dc8c8f1fa218e457790390b4e3d6486650398b1e16a42e0855f0ab63b842a9903916f2) (ReplayFast.packedGroup 6 0x34646758e4d08d238d478d90f69c6b110c7e68e35167a0fbc6ad4ccda1be32766dc851308d2351a871c24f21c533ce67986409a13193c86fd0df0b92172c2e286511a1232740678ccd1a0e40bc2f485e109fa441c6608f250ab63b2c5d18d4d183a2cf47704ecb963a17143288ecb0c823424203863d19b217246608d1b1a0e40bc2f085e91e4a154c3168c9d019e3fec2ad84cd163e3a543238513005e395c20086c321722de4303863f1dc22e9c2508bf30852344c04c83d12225330658e8a671982172468485c50ca2333431e8d07205e178428991071d2a191c64e80cf1f42192436190df09fa41fc31c81a3005e1ea472b8a731d9619042038cd9204e3ea4512887f10a624242e58bd717062edc56f8e651e862e8c6458c1f21723db42da8ffb1ff2237c5f482812162093c7c98b9e963f346c58f8f24a20f18f4203910707de0eec75a4d07963a32740678ccd1f4219242e286511d961904684840719b2172c2e490df1a5e066468390d1185e3cac70e8bdf19160eec7324ccd819a32767ac8d089d973b2c85c8d090b8a19442e590df193a40bc2f484fd199a2be41f78cd4993b342476590b9080e172c2e490df193a33cc82080cf019a35346068c1f1eae16dc8434d4d9a9a10dc57c8f571e8d410658e85cb0b923b2c85c8d09080e327467990df208206540ba8dc120d22fcc21b9005199a421a834d0691a3618cc3168609174e3ecc2c78553210d370668485c921be34c42899069210e16dc6e086091f6530366068ad89d9734242e585c90d86437c31f85d5093210247658bf7019e102424c85d5080e0334548863d0c7200a480d8d851daa191c78883c515b2338430590eaa03718f480d8d9920552fde7ac8d099a122fdc2e48c5d176534265958d0917ee172436190df207e42642f485e1199a0f141dd8c5b1acd42665fb8d09207e172c2e49099077610948888d1b18ba3b9c6358b570c12372a84ccbf70b96172436190df15b22e8c84c8f069a132fdc2e286510d86342480983c5086e0f04835863f187a34ec76383ed185a183c635858f1a713b1e7b68ec6987b1714328901320d618fc5fb84370b96172461e8bb319aa13f465f4c3da0260f042e48d090b8a19448358bf70c7e1b0c21283c51a72163c61e8c6a9a7316e42ea8c5b210d335666a8d3917f52b666a68ad8999b13f47ab8ccd15b1404e5fb85c918ba3c1a62dcc5b0a1a156c2af8ee10c8e2fcc8094d098b8a34bc8888d090c9238b41f84bf78b8a34bc320911117ee34243248e2d07e12fde5fb8c3b0c8244442e585c90d86437c6718d951a3639945e9863f217242f45d18ea70b6244525e9cbd31682300a6cad1110b8a172c2e486c321be365432490d11f2e39946e58c8b1b6139966a68e649f2f359c7cb85570aa23aea671c5c51876190488886510b921b0c86f8d2f19c60fe462e8b4d1ace346c5d38b9d0ab23e5a5a6cb4d1522307431c8d3120aa367431f85d5191a30bc7cf4bf7987619042f085e92222171432885cb0b92437c6978bf70c92341c86882a71fe22c7c2e04ff18a1a191c72b8d1b1fe22edc6a68c8b0c6218f47898c0715a63fe48484c3b8c8244442e286510b92437c8178e570bd230ec067855f1ace16ec7208ff1983a2f4c20b8ff10c7d30ee66085cb0b8a194416c902f09fa30ec6ea90490d86144c2f4850d0c8e2fdc4d9864910fe289486789090b922f5c5f290df20fe2bac68d85a915be3d0c5ed8be710ea235c66d8e5511a62f147358e77179e398c5a39091983e35347e64b479982214c31e85a91e86346c56f887f1f523fe45a3909115323efc6194aeb8b8a194481785e90b7d44462e286510b920eec68d9111205e17a42df51118776172469785c5086e18f48888d671a360f0431c86510b962bac62f8f970ca243c488e8c8b0c92191c5da8d071b9a0aa465b910e9f2f18d42ef85be95d717241dd85c51ace10943288aeb0abe3e5a575ca670b8a19440678aeb0c7e0eec2e48d2f086e44446b384db1a3629cc813842518ba446c6e284d10aae3ee26e2cdc5208a31bc6264dc595a63712888c6512222033c6814cbf8b1e176c8434f97a05e3e5c65f8aed2052437c54886390b921b0c88b80cf19460eec57886471de22b4c31f85d5210e2f7c2c7900aa05f437c16a82d9219e193c36185c91d2240bc0678f59165a2a4457b84db09aa13442ab86491f72369c1238ca309a2192431c86470346136c82a85c91a5e0f14635863d1786424480b910f1cea2b7465d8cb71ab22c4484e4fb98c921b0c86f8a910c72415443f85cb0b923ea45128bd705260a4465183bb18d6346c2df8e750bbe3ee430386349947328c84683f09b4f193c86f8a910c7217246d38ca895ef34e42b78d670a92151c1dd8ccd1945369e6aa80cf1eb2445c16a84db09aa13442ab8da70c8e2bdc71383f1077618f468d8e3f1eed36c66d88fba965b0b6481780cf1eb234e432786c31d22172c2e48425165a0fc46fc84d50c8e447c7134df98ade37e46b3511f9eb2375c32782b1223d40be16c864f0d86437c81786471f8238bc2128b2d1efe332475d4e2f9f820b6471786490c9e40bc3238c7510fe1b0c74885cb0b923ea451290cf21be2f5c6978d93078a10dc1dd8c6b0c7a3f3468d8bc3005e424426d85bf1cea177c6688fb98c7a3ee47c18dcf1b22427c46f8fbd1212))) (q (q (ReplayFast.packedGroup 3 0x164458e8d311a163f347138be2a14b144c6a34cc99992429258ec64f163a437c7accd311eb2393465085b71a3211a478d8ffe963b101c16c8b1ca067193c81990df1b2d40ce32790df0c7a33343208e9f0c920a4c148864f05b2144c8198e7f0c7e191c6c88ca11b7e16442c78c97005e2c1466183c5208d328628984691a8d2c7658e8ca0999b33343274d19a22e34648478f6d2095333666682d921be365a666cccd19d6437c64e85b71b7e36e46988db91c9a18fc0b584d50c8e11a47fe8b45193e110c31c8d4f1bae41dc6b14ceb8a26437c6dc4ccd999a144c86f8db8999b437c66685970c8e16442c78db9222e) (ReplayFast.packedGroup 2 0x18e46ef8d2f206643c46388f489a63193c8198d3121be11a46cb82d91d3e192477291170a2642940d18e91193e36fc2c885970c7a174c66680291eb2339c64b8cf316a632c460f8eb309b6389c56e83f9078a438a6cbc64f21be365a638cc710c9134be3278d2f2066365c16c82bb222e144c73f8ca10c8e)) (q (ReplayFast.packedGroup 1 0x165c28b90df08d2351a698cd310c7243c416a82d90c9e40fc88b8ddf1a5e40cc5958f4919ce33245a58cb116ae329c6aa8dcb1b863cba878d1171a62) (ReplayFast.packedGroup 0 0x6988d091b7134c66988d0f0c9d34c66988ccd0c8134c669886470c9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x18002100200000000102021000000000001010000000000021100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18002100200000000102021000000000001010000000000021100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x18002100200000000102021000000000001010000000000021100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 65, 112, 120, 168, 173, 181, 188, 225, 236, 241, 255, 256] 0x18002100200000000102021000000000001010000000000021100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
