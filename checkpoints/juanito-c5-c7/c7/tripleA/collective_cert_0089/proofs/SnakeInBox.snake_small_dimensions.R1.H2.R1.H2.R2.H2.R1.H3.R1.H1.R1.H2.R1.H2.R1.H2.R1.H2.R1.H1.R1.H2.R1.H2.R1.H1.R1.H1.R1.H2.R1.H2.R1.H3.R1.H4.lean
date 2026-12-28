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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xbf57723a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b62f26e)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12a8a4)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd7da8248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x133e604be)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x102dfe260)) (leaf 0x1e2384688c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x1fa3ec3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xccd92242)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12964b494)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf75e73cc)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x17def42a6)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe05b924c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1448d8)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x10d613424)) (leaf 0x1c236464899)) (.fork (leaf 0x16a2744c895) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc5d84306)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12263d272)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x104a07) (leaf 0x14f86e)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13be70280)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x108e0a412)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a625c4a893) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd2d9e33a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13d84a)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfc5f125c)) (leaf 0x1a232462849)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x158900)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe5dc4386)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x15369f28e)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11462126a)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 6 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc257d23c)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11ee3646a)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x12b826)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x165ec4298)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13766727e)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x105e04262)) (leaf 0x1ae34c49853)) (.fork (leaf 0x19a2b44888d) (leaf 0x1722dc4c897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd0599244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc216424819) (leaf 0x12c651278)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12e82c)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x184f022aa)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xe2dbe24e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14d69328a)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x110e1a268)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 5 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 31 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 44 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc958b240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x126645274)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf4de2258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x176ee62a2)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12689c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14267d284)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10ae0e41a)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd55a3246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x130e5a4b2)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x2bf)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1576a754c)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11762726c)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13e2744d893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 7 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 36 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 47 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc157b2f4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11de34270)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xed5d3254)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1626bd296)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x134e624c2)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1318b2)) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c4788b) (leaf 0x16a2944a885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xced96242)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a64d498)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf85e93d0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x181efc2a8)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12781e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14585a)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e615428)) (leaf 0x1c23644c859)) (.fork (leaf 0x16a2744a885) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc7d8830e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13a8c4)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf35df258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x150870)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f6774ec)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x109e0c416)) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625c49883) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd45a1246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12fe584ae)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x2b7)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe75c738c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1546a1540)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11562326a)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1722844c819) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(start h 3 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 46 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc3d802fe)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11fe3846e)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf05d93b0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1696cb29a)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xdadae24a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10915f) (leaf 0x1408d0)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x132834)) (leaf 0x1ba354698c5)) (.fork (leaf 0x15a2344280d) (leaf 0x1f23d45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd1d9c336)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12d653278)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfb5ef25c)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x188f0a2ac)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x128820)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x15069928c)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1358ba)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16e25c49887) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xcb58f240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x128649276)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12d82a)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x17a6ed2a4)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdf5b724c)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x145683286)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10c611420)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xd65a5246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13e8cc)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1308b0)) (leaf 0x1e2384688cf)) (.fork (leaf 0x12e23c43883) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xea5cd252)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x15b6af55c)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13783e)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc057923a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c63126e)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xecdd2254)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14b8e6)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x103e00260)) (leaf 0x1e238468891)) (.fork (leaf 0x13623c45883) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xcdd94242)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x129e4c496)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf7de83ce)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x1548f8)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe0dba24c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14968b288)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x10de14426)) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xc6d8630a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12363f272)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x16fed829e)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdc5b1360)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10960b414)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x123896)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12f65727a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x2b3)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xe6dc6250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x153ea053e)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x114e2226a)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1422644a819) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 54 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(start h 1 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 46 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc357f2fc)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f63746c)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14d8ea)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12581a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13866927e)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x106e06262)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a27446885) (leaf 0x1c23745089d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd159b244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12ce52278)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfadee25c)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1568fc)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xe3dc024e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1468dc)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xca58d240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13b846)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xf55e3258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x152874)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xdedb624c)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x143856)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1338b6)) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd5da4246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13165b4b4)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1005f925e)) (leaf 0x1de37c6788f)) (.fork (leaf 0x12e23c44887) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe95cb252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x157ea854e)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0x11862926c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1762744d893) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11e88c)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e635468)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee5d5254)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14c8e8)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13f8ce)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x105603262)) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0x1422744c895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x122814)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13c8c8)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf8dea3d2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15587a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe1dbc24e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14c69128a)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x10fe18268)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13a25442815) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x120810)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x125643274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf3de03be)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x173ee02a0)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdd5b3364)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1428d4)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10a60d418)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c49883) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd4da2246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1306594b0)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xfe5f525e)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2bb)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x156ea6290)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13683c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x17226444819) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 5 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xc4581300)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12163b272)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x16c6d129c)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdb5af35c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13ae6e280)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x108609264)) (leaf 0x1ba35469895)) (.fork (leaf 0x15a2744680d) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd259d338)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12de54278)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfbdf025c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x18c7112ae)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe55c3250)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14785e)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4b887) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 15 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x121812)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a492)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf6de625a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x153876)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x146685286)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10ce12422)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x124898)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13365f4bc)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x101dfc260)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19222443885) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xeb5cf252)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x14a8e4)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a62d26e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1762744d81b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 20 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbfd7823a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xec5d1254)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xd7da834e)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13466127c)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1035ff260)) (leaf 0x1e234464851)) (.fork (leaf 0x110189) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xcd593242)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129e4c276)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf7de825a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x17e6f52a6)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe05b9370)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x148e8a288)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x10de14266)) (leaf 0x1c236464859)) (.fork (leaf 0x1aa2744c895) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc6585308)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x122e3e272)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x10a17b) (leaf 0x14f8ee)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13be704de)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x10960b264)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x123816)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13d8ca)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x18ff182b0)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x153ea028e)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114621440)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1422644b819) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc2d7e23c)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x11f637270)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14d86a)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xd9dac356)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x137e6827e)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x106605262)) (leaf 0x1b634c49853)) (.fork (leaf 0x15a27446885) (leaf 0x1c236450899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd0d9a244)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12c6514a0)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfa5ed25c)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1857032aa)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe35bf24e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14685c)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x11161b268)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e2644b893) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 11 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 21 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc9d8c240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x126e46274)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xf4de23c2)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1776e72a2)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xde5b524c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x142e7e284)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x133836)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd55a3344)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13165b27a)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xffdf825e)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x63e)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xe8dca252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10a177) (leaf 0x157ea8290)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x117e2826c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(finish h)⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11e80c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e635270)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xeddd4254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14c868)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xd8daa352)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13f84e)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x104e02262)) (leaf 0x1b635469853)) (.fork (leaf 0x15a23445885) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xcf597242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13c848)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x181efc5f6)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12789e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1458da)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x134838)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1aa2744a885) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc8589310)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x124e42274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf3de0258)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1736df2a0)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xdd5b324a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x142854)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10a60d264)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd45a1340)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13065927a)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfddf425e)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2b9)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x148860)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x115623444)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1b22844c819) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 55 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 22 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 4 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc458123c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x139842)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf0dda256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14e8ec)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdb5af24a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a66d280)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1328b4)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd259d244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12d6534a4)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfb5ef3dc)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15787e)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1288a0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150e9a28c)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x11361f26a)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e25c49817) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xcbd90240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12d8aa)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17aeee2a4)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdf5b736c)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x145e84286)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10ce12266)) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xd65a5348)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13365f27c)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1015fb260)) (leaf 0x1c2344668c9)) (.fork (leaf 0x18e25c47887) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xeadce252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14a864)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1378be)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc0d7a2f2)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1388c0)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xecdd23a2)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd85a9350)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x134e6227c)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x131832)) (leaf 0x1e238468851)) (.fork (leaf 0x15623c45883) (leaf 0x15a29446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xce595242)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12a64d276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf85e925a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1816fb2a8)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe0dba372)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x149e8c288)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x10e615266)) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc758730c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a844)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12c8a8)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1706d929e)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdcdb224a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x109e0c264)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a626c4b893) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd3da0246)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12f82e)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x11621441803) (leaf 0x2b5)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1546a128e)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114e22442)) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a819) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(start h 2 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc3d8023c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11fe38270)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x168eca29a)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x12589a)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x140850)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x107607262)) (leaf 0x1b235469895)) (.fork (leaf 0x19a2b446885) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd1d9c244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12ce524a2)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfadee3da)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1887092ac)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe45c124e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14fe9828c)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x13583a)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e2644b817) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 45 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xcad8e240)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13b8c6)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf5de4258)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1528f4)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdedb636a)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1438d6)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10c611266)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd5da4346)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e84c)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x130830)) (leaf 0x1c2344678c9)) (.fork (leaf 0x18e23c44887) (leaf 0x1f23643c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xe9dcc252)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x15aeae55a)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4981b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 13 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xc1d7c23c)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11ee36270)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xeedd63aa)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1656c3298)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd95ab354)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x136e6627e)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x105603404)) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744888d) (leaf 0x1722d44c895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x122894)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12be50278)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf95eb3d4)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1558fa)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe25bd24e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14ce9228a)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x110619268)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 5 1 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 24 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x120890)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x125e44274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf45e1258)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x151872)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12681c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x141e7c284)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10ae0e264)) (leaf 0x1be35c69897)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd4da2342)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x130e5a27a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x2bd)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x129822)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1576a7290)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x116e2626c)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22e44c819) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(start h 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215429845) (leaf 0x121e3c272)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf15db256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x10317b) (leaf 0x16ced229c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdbdb024a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13b66f280)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x108e0a264)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a22c44888f) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd2d9e244)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12de544a6)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xfbdf03de)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x18c711620)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1478de)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x113e2043e)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e25c43817) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 39 6 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x121892)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12964b276)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf75e725a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1538f6)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xdfdb836e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xd219424829) (leaf 0x144858)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10d613266)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x13a2644a885) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd75a7248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x133e6027c)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1025fd260)) (leaf 0x1e2384688cd)) (.fork (leaf 0x19224444885) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x12a824)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x15e6b5294)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11ae2e26e)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1b62744d81b) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d2660ccbd1982209265eccd5197a204a66ac80b101a333e667839d0e15333e01d83990e11332e6668ccb11f933364778c9d11e1332e6658cc9198a23ac46c8cd3199a223443a887710c6215c03e884c999b330c6658cbd1982324c6628b7911d6334c47688d519a223044538ccd102620946678835108a2162669c8db11b21d7443e4cd191b6236445787611161333e65e8cc119262de446d88d9114e22a444a8897111221cc6668813104a20d44228855109a213c05b84050e15333644b889511b62364405880d0172101c3854ccb9986332c46b4cc3919232544654ccb9996331466488c5118e22bc4588cc310ae21dc5bb88a7198f22543af889696ef2ddc4464cc3916222bc4268759109d33266628cc910b933166628b79108d33166628c93106d33166608cc5104d332e65e8cca998332f46608814997b32f46488800997b32f46478cb90fd61fb43f187e50faa1f043dd87370f79332e6658cc1198a33245bc8c93115a2ddc44688ab112e225440a8827106e211c42e887710ae2164426884f108a20d441288131016203405d84090e152dde6648cbd192233046628c9316f232ec5bb8cbf10b61fac43a8801111e2054438882710ae20dc4234cc999922de44244cc99992324c41c4cc9998a33244144cc59982331440c4cc1998232444014cc1997a33043f84cbd991e32f43eb4c8f8f9e323c3e84cbf997e21f2665cccb16f2324c6648cc519223304448889310fa32ec43a8b7710b6212441c88291032200c3f78cbf8fc61d043f24b7790fa21343ab884e997721f4431875b10c9332e6658cc519922de46498c91197a21e443d886310ca32ec4018819105220e4424885b10ba21344238837104e20544008b770fae1fac03f87e296ef1f3c5bb87d09977330465e87ef0fe21f943eb8bf10fa1332e6658b79192633246628c91198232f465c885f10c2213442488391052205c40c880b10061fbc3f887e30fb200543dd87c0998b3244662880499231fe464887fa99972de4665884a96f320f464d883e9997324c665883a992720b4649882e99973324665882a99933324662881b103a202c40287f916f21fea665cccb1992207a665cccb19762022665cccb197e1fda665cccb19861f82665cccb198e1f32665cb7116de1ee2664ccbb198a201a65dccbf19761fd265fccc3197e1f7a661ccc719861f2a663cb6f16da1eda662ccbb19821fca65dccbf19761f7265fccc3197e1f22661cb6d16d61ed2660ccbb197a1f6a65dccbf19761f1a65fcb6b16d21eca65eccbb19721f1265dcb6916ce1ec265ccb6716ca1eba65accb5166532de5988cb58e3a2cba655ccab144932ce6558a22996332ac5104caf9956287a656ca1d19571c5450d4ca980121df40054ca780121dec0054ca580121de40054ca3800a1dd40034ca1800a1dcc0034c9f800a1dc40034c9d80121d8c0054c9b800a1d4c0034c9980021d3c0014c9780021d340014c9580021d2c0014c9380021d240014c9180021d140014c8f80021cf40014c8d8e3e1c5c3954c8b8e3a1c543944c898e2e1c7c3934c878e2a1c743924c858cc6002a641c6610015320632f800a98ff19740054c7d8c8e002a63dc645001531e6321800a98ef19040054c758c7e002a639c63d001531c631c800a98df18dc0054c6d8c6a002a635c633001531a600586310011319e005862f00113196005862d0011318e005862b0011318600586290011317e2e9800698bb17440034c5b8b9e001a62cc5cd000d315e2e5800698ab16bc0034c538b5a001a628c5ab000d313e2d48006989b169c0034c4b8b4a001a624c5a3000d311e2cf8006988b16740034c438b36001a620c599000d30fe2cb8006987b16540034c3b800e164c0024c39800e16440024c37800e163c0024c35800e16340024c33800e162c0024c31800e16240024c2f8aea000a616c573000530ae24b8002985312540014c278926000a612c44f0015308e226800a9843112c0054c1f8892002a60ec4470015306e222800a9833110c0054c178882002a60ac42f0005304e216800298230ec40034c0f875e001a606c3ad000d302e1d5800698130ea40034c07874e001a602c3a5000d300e1d1800698030e840034bff873e000a5fec38900052fee1c3800297f30e140014bf786f6000a5fac37900052fce1bb800297e30dd40014bef86e6000a5f6c2c900112fae163800897d30b140044be7856600225f2c2b100112f8e157800897c30ab40044bdf855600225eec2a700112f6e152800897b30a8c0044bd780120a840054bd584da00125e9c26b00092f461348004979f099c0024bcd84ca00125e5c26300092f261308004978f097c0024bc584ba00125e1c23900092f0611b8004977f08d40024bbd846600125ddc23100092ee61178004976f08b40024bb5845600125d9c22900092ec61128004975f088c0024bad844200125d5c21f00092ea610e8004974f001410d8006974b001410c80069747001410b80069743001410a8006973f08240004b9d840e00025cdc12f00012e660768008972f03ac0044b9581d200225c9c0e700112e460728008971f03540004b8d81a600025c5c0d100012e260258004970f01240024b85808e00125c1c04500092e06021800496ff01040024b7d807e00125bdc03d00092de601a800096ef008c0004b758042) (q (ReplayFast.packedGroup 6 0x36545cb8be71915390634087a10cfd38fe0868c8a9c7b10a43854e3b849a321a71cc07300da321c169824d061138de0278e3580c2321a719c6e306361c4a718c1fd0e352f16066870a9c5b1c6c71685810e3206e40fd8bc5040138be0dc87189c5b160c10787189c572df46434e298e22389425681490e25389e04e8731014138960ba87109c47149429087110e2605240ba4e2183061c4a70fcccf1bb1387614682810512187c70dc57f0e35386624d853c9c2f0a0419b4e158e3608340dc81fa9c2716dc2d88c889c231c2c21287850845383e061870a9c1b016c0268c869c171c44250852b09d938260c98189032a1c4c36c87049c0f095412d87190b021592702c1dd0e31380e38584250f1610a2700c6670cca32326ffc61f0c42178c2fa8c889bfb0b5416b84d89bf705cc3884df987e60fe43914df78e1636ac64483f5084937d61c6838f0e4537ce16a833c9be30e6c2424def887a10ec0d64ded99b2017c2704deb8e120e542a0836a9bd30d441898de7867e1dbc19e4de599b2053422c84e09bc70d446f0c18b0359377e23a85189bbb065c0c58dad09421c4a6edc11f0e19376624d84849baf096438c4dd5895a12846d44dd382e21c426e8c7090e72373e00c87089b8b371455c4dc39b862c1a6e6cdc51575372e6e28abc9b93370c5844dc78e16176c1fd84229b8b2ad46508ab69b872c0c6538b049b830c6419e4dbf9b56322425284e09afb11d46be4dbd83261c440c9818b032e1c4c25084ea9b17362c5664dbb9b162b3a6dccd8b15a136de345868d1b6b05443874db38e1636ac64483f5084136c621e8437014536be65282a89b5b145c3894dab87760f3c6444da982f21c426d3c5ef05161c6a6d2cc9f05a6089a6d1c70f05aa05426d0c5870b02367e0f287189b3b04843864d9b87fa02d43894d998e1610dc2f484229b2f1a2c34a83369b2b078c38c4d9383c21c626c8c24b0482321a6c7c247047a321a6c6c5d90bc232226c5cac919462b2a6c4c2dd0d361c3a6c3c0e103513616161870c9b0711640a784d89b0317742f68c88987f1c34078810319c135fe3828703185230be61787229afb11b46464d6b8942137a6b2c2d3066d300637f8c5b0e0935ce0c58189031a358c6b9868b0e221a9c60081a10ca61b4c3bb85bf0b6617146b28d6b0e31300634587110d4e194c36985bf0b66359438c8c0108c235e638682c11af1300638884a5180213aa6bcc031023935ce6b1818d0312062c6b98d790e1935962dc8d649af31a2c38886a71af235f436b8d7f191a30fc32882c10da616fc38c4c3f9af235f436b8d7f191a1c4461f84a51b021a2c38886a71912360c3698c7318ee35dc37f4d838e22313c62484e718fa1bfa6c0c7111afa1b5c6bc8d7f191a1a2c35385b90c961b4a61fc68b0e221a9c27684eb18fa11a463b86ff02461b4c62a84591802322461f84e29aff1a2c38886a7094635bc27684eb182e30046bf8123023e1ccc38484e307a2322462780310da6196438c4d7f85860b043698719189e16f46444d7d9af21a2c38886a70e061c143338c8d094635bc27684eb182e31546008d7d05860b0436985bf0e3135f6091811f0e661c2427183d10be23222600cc0109c535ee62a8c01191135e638886a70daa19943824d778e2213b427384a51aeb31546444d738e221a9c38681351a8635cc36a86650e0935ce3888d51191a12342518c1d09d935c62f88c889adf1c44251846509d935b664484a507a613aa6b5c4a509d60f6c04e80310e1935a602c870a9acf0f6c2754d65991217c436b87029ac713d40c487109ac311bc23c8c8c9abf0dbc3844d5d8be2176c3124d5b86260cf26acc65b0b0219ea6abc28b0bd20cda6aac28104fa1c2c6a9c39b0e35354622b84511919353e014805f01353536129825b0c41352e38986dd0806145a6a4c5c70b8a16fc04d80310e31351e6538c8a9a8b091411d8c869a87199c6a0c64b0d0134fe0aa870e9a7b0b0c1824d3b878a136269cc711020e05da69bc1e70e3134d65b18b729933326454a4d3399322a4a698cc99152134be64c8a8e992f325c4ba4d2d992e25ca695cc9712e134a664b896e9a4f325c4b64d25992e25aa665cccb121d333666688fa9a47333447c4d21999a23da68fcccd11e9347666688f29987330c46a4d1b9986234a68cccc311a1345e66188ce9a2b330c4664cc99992230a689ccc91181331666288a49a2333144514cc1998221ba687ccc110d9336e66d88529a1b336c4284b7996f2210a685cb791081324e64988329a13324c4184cbd997a208a66accd51021341e66a880e992332443ff4d0599221ff2647cc8f0fa9340e64787d2997332e43e14d0199721f0267fcb650f5933f638f869e99f71c5c2a94cf98e3e12da67bc71d063933d638e82f099e71c540eb4cf1988a175c6444cef8c3e188462287a7191133b60ac870e99d7007c3844ce985ce1c42673c4a1095a33960bb871099c706240bb4ce1824a1c3266fc719037208340ee4cdd8e3215fc2c3871b0372077266bc57f0cf52dde65282cf05be0aa264cca8b19322a3264bc967192e25a2664ccc5115233245bb4cc59982331466b4cc9998a332443b4cc199b6330442a4cc59982331442c4cdb909a213c66cc05d0e160f34031870899af21cc444888b197621b2660ccc116f22112660ccc11926) (ReplayFast.packedGroup 6 0x4f425987109f331c2c1448e549f2f15bc38d4f9580be3e4e015809a9f2316043424f8f80da01cc6434f8d993e16827c5c1890db21c4a7c4c66b0cda1c8a7c3c35305ce0c2278dcc7d1e35323e64787e89de73bcc4bd4f859de625f27c1cef312fd3e064e589cc9eff272c4e74f7d93da27ba7bdc9ed13e13bc677889fc9ef33bc44ff4eef9dde2aba776ceed15ad3bae7758afe9dd33ba45874ee79dce2c5a75dcebb16713b8e7718b409dcb3b945a84f779de626027bacef313053dce4e589d09ee3272c4e94f6f939627527b6c9ed13e53dae4f689f49ed327b44fb4f679de228027b2cef114053d8e7778ab09ec33bbc5594f5f9dda2b627aeceed15b53d6e7758b009eb33ba45884f579dce2c627aacef313093d4e7788a049ea33b945a94ccd999a24327a7cebb16753d367718b429997332c4924f4b88f611c46464f498e1e301426c83d119113d1e07780f719153d165e18bb501413d0e2a3863a9e830d941b087229e7f39c40c14f3d8e1609dc05680c89e77170c3d18d8506053ce624d867a9d5333641e4809b189b00a43844c49989231343814f3380ae026a78cc49f0cf53ca6794870b1e320c943c08f3304b203642d98ea90e1e1a2c79a86ef1b1a184460286cb1e6e127c33d4c058e1e137c60284d89e6f13fc0d44f3581b21154384870d005a015c04d4ea98e160364754870c9e67171478c4f3180d2321a793c4850912306478a4e898e16333c1cb8e889e5f03d43844f2599b23c92794cf190bd21e04794870f0d161bba794cf190bd21e04794870900be3cbc07a870c9e5f36dc3774f2589a604040a84f299e523c642d985b91e4a1c4c77e85c70b8a17a419287811e5e3c9c6484f2f9c220364754870c9e533c642d985b91e4a1c4c77e85c50b8e17a4196832f0c2e3ca406c8ea90e193ca670884230e12333c7804f258f023c642f483131e4a181c794832d065e1bbc34386b70e0e3804796848518321222796cccf07263c043844f2b80ca321a794c6770dde1adc3834f259e3217a43c08f250d161bba792cf190bd21e047938f2499c7338c3884f27893e3c9a792c5e9064a0cac3c08c911e4a126c793c6ef0d8219ea792c1af035205f406c8d3f19b2017c20f83930e113c8e174830c9e43188c20f842318ba36aa78fc189035d2e3606b80a1171a06ca78ec189031a1c4435387029e3730746464f19864a0cac12b8ef70e193c5e1fd8dac9e2b320c6464ed18e1e12947684f13868a3be47504f11980e302c6d64f0f81b23c3602c809a9727368c5c98d3e9e1715fc38d80391e013c2666784849e0f014c6434f0589421382781c3451c9e3be43814f018afe391c77fc1b90e353bf61fa83fb19113bee6678393073638543844ef9832a14c43884ef785820c0a77ac1e903da1c82689cbc717aa032a664c3031b0a19ea680c70f09c21e6426d4cb98e12005c396801a99a7356438c4cc388da1232648c43b087a06a266ac0b1190d3346128809a997f32fc4424ccb999633366668cd11982336c5bc8c93197a33546488c8f0fd21f8c66188e711b2343c040886299a333446628cc311ce334c4424cd1998623a468d88e719a222f265fccbf1976343c4434cbf997e323c3f48c9119aa32f46498b7919b632ec4344c8f991e32e467f87ab0f5234043dd872f0f79330e6618cc91a22225c44a8d13115e1d7c4584ef392f2127c4bb4ef19de21c4c4fd818d13f13bc64fd852d13f13bbe5558c9f15593bb6776870b15a60a3456a4eed95aa369c5694eeb95f6329457e4ee9961a36145854ee7962632a458a4ee5969e38cc5a64ee3967a393c59f4ee1826e055276fc1510e1d3b2e16b8eca9dbb19643414edb944e150c5144ed9946a28dc2ae85570e453b5e014811c9dab01bc03887209da739ac6ed4ed1876e1372767c4eb0e213b363898401095636b2765c6ed066d3b263858ccf072e383c763c0570e113b166518c889d870c2c1738ea09d83129c0a487109d7f13843874ebd85ce0c2a75dcb3505ae2cda736c4a11cd93ae612983049d6f06143894ea980b23aa2758c3571d613ad60e787209d6704140858c8a9d630b541814eaf80d6089a756cd850d013aae1288ea98062026a753c36b0e113a960c58189031a1c44751c6a70e093a8672787049d3f077c39a8d369d3b324466a4e9b84a60c2274cca270a9e28a274bca35146e072c0e987209d2b2edc7124e938e26050405381869d231c2c70780c700d239c2747c3d307aa3222746c7010f361c1a745c5710e353a267078e8780ce1c22742c70b00a6398605480c89cc7398c7304e838b02187a740c71b03fe1ce41024e7f8a42149438981370e2139f624f849b035d39ee1478293190d39e638884ed0f22139273bc1570e1d39d672f8d8f1c6b38d4039809c9ce717e43114e71814e02b46434e6f8afe19fa736c7110a3e13c42764e6b820e040c6454e69891212146418d509c6b389c04d87511c69399e09b814909c13996387813702ad398e0cc85230e25398629387109cbf01b402780a29cbb0d540c981aa9cb700a46a7809b0e1e336426d4d9b8166366c6434e598c46312430f4e57877a12ac26d4e558e1603143aa80c69ca71c241b8878306d93946014804f013d393e17786b50e21393638580390189392e388814902ed3926700867e9c8f15fc2c38e4583f61c6a721c7090036))) (q (ReplayFast.packedGroup 6 0x1a4432b853f1f853ff67fe8296a06738043415031872e1212817cc8d095211b47ed502d991a38043518704a05730842465029872e3762813cbc31b51409615f82b91915408e591866f164140862be871aa03f380433f501d9c021c02662ccc50339406e23a8488a03311d46465013829633927fbca4514823fdc80950178c961a8c3695015993a322a809ca5914aa29bc5358f831eee2a7c54e8ff91a162bbc66d501185da0c12805d00b0e19403e18b900d8a421c4a805ce6b1fc140263818e4f0611401e1898e010e0940160168708997b30446444f4f85da0c227abc243060d32fe3108c5319dd3b9e5278a689a3f293c5324db9945628e2657ca2b14793df67be8cae995b3df46564f7f933e3dfa776ceed1b713d664cf8db89de73bcc4c64ee9925624fa6e4c92b12893d7e48289169a3b241448e4d159a2a3472684cd091ddb3bb47af8dc91dd23d6468f8ee69e4339647904d1f9a3e32fc7ab4f438caa3d0a65fccbf1e9d323e6478cbc9a1f323c6874cc1991e3302649cc8f192534266478d089ddb323c7764f5f991e3d7a6e4cc8f1b913ba66478ee89eb3323c7ac4ee7991e3b9a68fcc8f1a3d3d5e6478f569e9f323c7a74e9d991e3a72771cc8f1dc532fe6478cbea00719c42aa50018dca12e27ffc19f03b53ff614d82989ff70a6c0ec4cc586420c7a660ccc11989324e660889e9a1f343c6494e9d9d3a226a771cee3113532f665e889a992732f44504cbf997a32fa7a8cf5116b134366868b58996b2c9c65a4f5b9eb62c7a66dccdb163d3d867b08c929ff33d845734d259a4a2b9a64cca7519313e1653a8f849fef29cc7c24ff59492297267fca4714b93da65248a5e995732ac5194f559eaa28ca7b7cf6f1ed13d967b78f649b97372c7b24ebb932e26ba68dc9971361325e4a78c969997332c49b4d119a22346a662ccc51d753a7674e8880997b32f44404ee3997a3b8a682cb5b16b9340e3dd8d029a0f1ef46814f4d8f763d325bcc7bd1e993bae7758b1c9ec73d8c5bc4c939ec62ba2685cf6315c53bbe7778ae096f33bbc5724cbd997a21a2660ccbd19813a7665e8e9c9ea32d2c7a84d0d96923d42772cb471dc932d65968cb4996f2cac65b4f5b95ea3d6a66dcaf31eb53d865518f609a4b2a847b04c99951232627c2ca87193134ce5428d329f072a0c6994d31950234c27bbca7f1a6134be53e8d2e9eeb29ec6974cab943232aa7aaca17195532ce50a8cb29de3284c6594cb1942232c27bcca0f196132be5068cae9ecf282c6574cad941232b27b4c9eb1ed13d964f48f689ed7279c7b54f5393ca3daa7b6c9e31ed937164f08f6c9ef7277c7bd4dcd93ba3dea7bec9db1ef93dbe4e48f6e9b97271c7b74f71938a3dc26c5c9c31ee13dce4e08f729b7726fc7b94f7f937a3dfa7c0c9bb1efd34266848f809b7326dc7c04d09937234244ce4eed93423426684898a9ebf34244c74c9792ca325a696c9631a593d764b08d2c9a57257c6954dc392ba34aa694c95b1a51349e4ac8d289b9337246934ef392aa349a684cd091de537264ab8d099a1224f2774c9411a1334244944f59925a342668489149dcf2464684cd091205347e68489069a4723946914d2191c634827abcf571a3d347646f8d1e9a13342468e4f579a12238268dc8bf1a353aee45e8d1a9a3322ec68c4d17917234627a7cf4f1a2d345645a8d169a13342468a4f4f916e34266848898997f342444e4cc1998232fa687cd0f197d3426684887e9dc7220c684cd0910cd3a76684886a991f323c74e4d3596c234d2681c7a91a053d363d58d02996b32d47a64cb7996e3b8a65accb51e9d32de65b8eba9eb73d6c7ab4eeb9dd63b9a7adcf5b1eb13bae7758ee89eb73d6c6e44eeb9dd6370a7adcaf91eb53bae57b8eea9ec33d847ae4f639ec63d7a777ceef1dd93d867b08db89ec73d8c6dd4eef9dde362a7b0cf61158d3d8e7b18ac49ddf3bbc5614f619ec2372a7b1cf631b993bbe7778dc49ec32aa47b04f63954e3d8a777caa51ddd3da67b48f529ed73dac7b24f6d9eda3d9a7bdcf7b1ef13df67be8ef0992f325c7aa4d2d9a5a3dd2695cd2b1eed34a66948f829a4f349c7c24ef39de6254c6924d1d91ba347268ac8b31a2932f665e8cda9a1334246864cbd997a2de2684cd091a1532f665e8c929a1334244108d070fce3412681cd0319fe1efa7f9c5c30e313abe5af8b611a693c86790870a9b7f36fc3874f4388b63d0a6ffcd5d1bfd3b261cd8ec8993f327c7574e8987363a22754c3c11d513c760c58f1c9caf395c3874e239cc6388a66ec58119b9344e689870a9ba337446754ff199520b2a7f7c1870e253fb628d8712992b32542184feb8a261c4a7f4c5150e253f9e0ef87189fcb10943854fe380361c227f0c1230e193f7e08e870c9fbb139c3884fdb8a321c4a7ecc4e50e213f5e27787109fab13b43884fd389d21c427e8c4df0e1d3f3e26e870e9f9b10843854cf59c9e33d27e5cca30ba93f2664d83b29f8f329c3244fc58ad21c627e1cca50c753f061b687089f7f054c3874fbd88461c2a7ddc41f0e153ee6213870a9f6f0dc43844fb5818e1c2a7d9c4db0e1d3ec626c870e9f5f03243854fad83fe1c6a7d5cc9f044d3ea6101871a9f4f00743844fa5802e1c227d1c5670e313e862b287189f3f158c38c4f1b99063c6a7cec211041a19ec32a87189f37) (q (ReplayFast.packedGroup 6 0x466612b8ff2a32f1c2c8318e710bd64354880519599b20f246da50698c3e396431185b920d1464e019870ca3233e6c0be9148a31f127c246518d85ae1ba4719833ca31735c464486e10e05359e6b38710a3130f048c3c4f31f9d46163858efd1fc943a63858fb521d2435a662ccc50335460e239846b0e45460601c82891c1d45166678397228a383a8bfc6d922dd45f635386fe9a231c3c16a8e769a3f44043844d2f9eea34bc8878d1ea2d73bdc124916a998f1c2c2f48fe51aea18927cdc1431f361c4a665cccd124e332a660d051198222c44578cc71a21443e53b910f14f145ee55f917b0e32095c560517b957e170c5604ccd999a43f687e87090e1a240407e88fea1fb240422e88fea0a341443864d1199263442837d06f21fa1c628aec2df22b931166228c411d4d436666790d8a2f30b5419b51779fc21d0c67051758a4214f28b9c76b0615389609d8e24a2e300c412880a4a2df38cc19f516d81e6056a8b5c23f190d45a651381c11451459e07f8daea2cb06e43844f3f9e7e1c4a8b1c2550605458614483369c4b01b4712515f82521c4a681c51f0a7933f604d80a3176e2e146435003a0061a8467e4f4d9e9a0d9c681515d81ee418615f9060a2b73ba4779515980ce36d28abc70922ab06e47d251539c621d9c7d651518cce1c128a7cfe9181e3f6a608cc0d182236b28a6d075214145268a48712a2973d141218304a29335f47ed4f139c663c4a8a3cc9b0be2384a8a2c2890e35450e8218484a28306ec38c513f85d6339289ec4ab1f9d44ee2bb85f90c4d44e612a8ef6a26f0e4c22a8484a26b2f947a3513398a636f2858d0b10e1543c615e90f0a26312947d94d7798b61bcc37b8d76a25f188c3cf8624a25b38a47d94c039f76300c7de512b8e160e4c7088fbb18ba3912894cfbb1f7a300c62e8e12a24f1c2c1c983c91f75449633f86f50c453fe62878fb2a093291452c8f8521522bac520911714aa298c5308a7103e23e0c6458a9f20923fe2891c6230dea1a0a88bcaeb222d44860dd8fc2a23f28dc3b48a34a23b289c0e38a28a2373bf47e6511586a6423e0c981aca0cb06240d64ff994763fe45288cdb14da419288cc89707fa225283bcdcd12863e0483b89a2a1df42a48778aeb148a29647c29119211e298c88a8a60a2332bac8779117a1523fda88ac1f11915444e431807510c944461ec8fd8a21f298c3b68a60a21b17ec2198622a2170aec64551099ae2188a883cc8d1c021ac438251059ca6308c24351038e1e03d46da51018e360e5c84450ff8cca3a8287eca270a9228a287dcc8d1c02193434150f98caa151c7e150f79fce1d9c6c950f59ae2384c31350f394c629840f981eb0e4143c615b8c8aa19b00c486650ef9532161c54b50ed8f2e3eca63ccc790e0140be817871298f331e438150eb8c021c1a874c0b11c19439e1768e24a1cb31e470550e39c021abc38350e1a19639c47da50df9f2a1c6286ece7121a9436e853848521b310747074d479a8e3d2a86bce0f0ebe033a86acbc50e8e3eba869ce010d01434664381411a7d32562fd8c94a19f095438c50cd84aa026a865c275050a321a5e0cbc1190d432653181f114c1431e7c780a0a18b1a9c7ea50c390c60f6c43250bb87fe42ea858c0f901ea1c241c990b11c2143066068e52a1131c6c2bd9088a10739141e59082a17f429c01c90bd88aa1c2285dcd9b07ee42e66508c88a16f03e407a90a3090942d63258682a1671bfc33b8626a163144424350af86fa1c8a7a1cca51e853b5e07a8ed6a15b15147c650ab8062364404d50a995ba17f456f50a7999e1212852c70b19b2017c7dd90a387261c22850cd710e05427e6cd8e20a13b1a943518efd213735f47f4508b88d2422a84cc0591c1d425e53181ef14c139161dc83cb19113bd638d8ef51c8a1d9c718509586d2394a745cdad1fd230848164c8199023a2a843c3f5210e3bf2849d087191142464898eb31221423e5208a5514e23e0c54f8ff919b62bbc6858a9d1eee29ac5368a6314c229440f78a3b190e28dc0ea8a349aeb31746ba508d95ba2b7c1488295190d422e2328c8ca11315047cb50879ae21a943814e458e363eb472281b51de942162d985b91df9420e2d99058a10304f409b8dac9deb01c40378ef51f1d41fe3858c891dfa0ee471e507d8b7e3a0a83dc0a10e7e028a83cc3ff07ee322283bcd27132141d67ee8c0b1fa941ce0d88765035141c665a8d0ca0df289c0dd8a28a0db3c640d4506b80be1c22834cc5d1911419e38887130db21c0c6b884b11e223b3a832cf7715de2a746854e4b99ce392c38950638e1639c47d75061836e36ba82fc1b51f5541762e28e1c9d3f3a7c38c50479ae2411a82dc70b07260efc7dd50599ae218925d9cd951766381282bc71907260e6c384871b19bf00b466f4ed38e6603ec76950558e1e1c4418c81371cca33b416f82e11cd636a46728b7b96f62f0c6435053811a36d2828c7e300661f92827c9871d822622826c9130212244275ac1c91d6935c62fa8d709e4b3eec7928484a03312346619018a097225c0578894a09328dc0e88a34a08f18943d28620a08b306c60c8fdaa087114c22d8e00a083306c60b8fd49aeb301c6ba4cc5998a33da60fcc1f1fb940fe7358dd2a07b1a9c767503b8a823e7a744ce89090940e609c8e76a06f3afc6108c8ca06b) (ReplayFast.packedGroup 6 0x2f243858ecd050e322465090989753333c24d8484a49f2f248d2924f1752026a929c2c11fbd49261ac923709aa131c26782dd24920cdc386925308761c2c144924aa4a70cdc07181a9093e1214925839b22c21c2a8e5c06b2395494672780e3035a3be40d4849f07c63b3c386815f022e48f40ad524985ba48dc26a84c7099e49240fc924b0e19493e8d29234a49b0b941845099978a1c2c8f28c87015236b2924c4d524923a2421d870b01c64262744c0e30352127c7445249999e429c242849b24913d167a282430611492e925924d087e10ec38580e300b209dc1468287178a433491a87190052347a926c0e30352127c242839b072e1c2c3848277050e03d46f6815b178a2e1c643916b176a356438c524b999e429c242849b2493038c0d452479aea1c0a806c3192019363e04d80a300da363a919cc7f0e052eae12580650506417a922c7131afa3bf47f6879d1fd545161c99144a46f48dc071924506b206a27ebcd7d090d48e67c487230bf21bfa922c69109aa463c24f92450e26350c6be5245a48a1354386918f093e121485380e30d22131c26782dd247a48e438480f50052056c7d281411fae353c5db8bab190e0c649194fd7886e0f8c8c08fd70e363c6c737524589aa127c07192370d22350c80c871303120d640d65243826e383c85b815aa11f0d448475241882e383a91fc3132291385e1ad8e169a27196433d5237887e14ec07184d5098e133c2428ccf247a48dc91c8709234a028c5db843b0e16383c5e28d13050e47ba91ec0591bda1c2c91dd1370e1148de29d84d5090a038c91b8709247344dc8a252378a76135416e868b087e121466780e306b20cfc19e876f0e360e6c3858bc5050e09dc8d2923581462edc8f752338d160b741ac8df30d860cfc3b78cd70e354696014870ca1b70a3486d4ccd999a24d2660ccc1234948c62f985f70e4548be0a481371f6548b622e87090202116438750838772420a870d0e10e15415618b9054a28b451438551298bfe44a285fc49f217d3b4e769870ca4573c143874deb805237aa90bd2170e15481e02c9206a3af475c3845181a3021c2a8c4d1890e1d429602c90a4a45300c43864fab80ca3eaa8aec2cf22b945de8bb870ca14f127c85350d5a1aa1c2a913c315068548967608eb6a4471a9c3694cd181c23342902ca5114a64814526522184e209ec7c74deba32600c46f58718a43f05a4388521d8d4a1b4a90dc35d23e54866160824f0605485e1e483951f753b6e88e8edb0e35485621d85e70c3d484e3868031020e0ae46ce521180523382907c70b086e3eea906ceef15e1482e27b853ca2031c6c2f291009daf3b5c3865209930e3e6c4c450dda1ba1c2a5dbc09b176e028a7d5c24d05b63eaa81fd03f0e21481e3878cd900ae42f47d852059496447c6dc5203999e121260fc7110d4e307c81e5201a4021c3a66ac0a919a948067d88c05078e32228ffcd331ec22a74698cf771a62443c53351fd81ea03e48188708a3f71b6c6464c17982e3074246503da07a1c428fccc9b190d47de38986d91fb534ee22a8d3aa3eb1c2407a8039005a06e40338fa499bf337c38c5199a3320c0a8f9c253060547c62c0867aa3df2e046434db38be217d46d951ed989a121a5f9cc71182e32327cfcf9f17e63f128f5cf8f1b2202728f4cccf0072121422d8708a3cf09dc6e051e58e16383c5e282871ce1478e8c9809c976b0c0c5da830a9b133624345830aa3c317a4312515b8bd21c2a64fc2db048a09e40e18c9e9b37225c44a91191b361c4a7bdcdcd1ef627647ac8cdb22b53bae5768eeb1649469e3848d0700222de2690cd21234d459e0e291669b5f36bc0e28708a3bf392c7e851dd838e1c2266dc93b08ee24e27b0ca9f1ec2342c66d51d5a3aa28da8edc70b086e416a8ecc3c31911475e012800d1fc5397638880e11cb947562ad8a34a3a712a468051d18b6616e464451cf9df214cc0d54cfb8e321c6c0dd8cfaa2b31c3c07a9158a39b39ac09c8ce4a2371c2c722911aa0df1c3c22a83c923821e5c7d8511da23a41bc38451cb80aa321a66dcaef19b5472621d81aaa38f393c76751c59226422c48851c38db24282626c45908aa31347ef4f3380523cca7a4c70f08aa3d228e0c70f08aa0f247d951b78e1e46dc64651bf8bd210ec30f504f930e262482784ad0e2546f62518fd0a37724ec49c91b988ee04b438951b79aa212a47e84fd78e223f5c3cd8fd2a36b0bac18551b398f23c543804ddf9df23e2c0c4902f1bbe1c4a8d8ca370ab228d28d7c24f1ded46b60c481b2a3571c4c2508d4aa35309fc7074d23a2061c22676c4d319d9466e7dd919b1c79325e6c08fbc9a13371c3858e4520fe178c7dd50699f7a300c8344e619cc21c2a828c02b1c69412602f80a4a2f745ec58d9048a22f45ec58d91169fef2c6c8bd8ff6a1df2c6c8bd90ee9ec745ec7b150fda1fa41446844ccb9996325a647d051191d343e8288d0e9d3b414474e4ee3a0a23b8a68ed0fd1a3933066608d22992741446494f61a2f63d827adcb1b1eb53d7e87e8f5e99b72c6c66d4eeb96363baa692d17b1a49342e8bd8d0a9ddf45ec7774eeda1fa414477651a7a1fa24228d2d0fd121533366668922a34735cc0d65159a2b21c3a8d0cfd10a1a12328cfcbbd179a38328cec1351ab1466e6038c591911422638d83952111)))) (q (q (ReplayFast.packedGroup 6 0x35be1e480290e1137ae8f887189a3f00a40188d1e9e1f0e6c7dd4d1f9a3e1c6276fc4ff1dbd49661608304a2c300c404f50719a0a408c838519d81ba0a7a6d3cda7051a1c2a8b3c0ef1d0b04fc0ad525b86b20b7426a84d7246e1c3492d8e85187a459c8cc919d22c217a47dd51619d0a0b7426a84d7246e1c3492d8c3d22ce1a5c26384cf07261c2438680f523320b0438c85c306120af48b0849f1cfa49640148ce0a2c346641608d590e31467638682c10e3248f406c919d0351459e1ac8337067e46646d382c10e3216c42e185c1214a459c8b08f0f1bd61c6a8b3d127230a1c2438980f5062e056c09f90f09d0b496c91e870d246e135c26a82dd1d0a00c40148deb0e121c6c8b38359066e45846d39126a2cf1c643868ceb06ba47cc070811b035133ae2f48e82a4b3393c77c816724b21c447ea91fd9952422a742d25b247a1c3491b84d709aa131c26782dd06b23a1419b8ecb231a0d0c34c869723fa0c0c1858ceb06b20d0c8b38e4f1df23c4c6148e01062e06246b78fd524c23c6c8c751678e1a06b473e81af216e429c6ce8df1226e2f9438d870922ce2e5c6458beb1d02161c14e861e972f1c2464e8b971c023f8c7208e2e99d70d64386830b1c9e0c4c18782e305ce0d143898f470e2206b473e81af1b3a429c8c78df1203244dc38d84690e123f548b3850919163f945cb80bf19d547f6160871923fa3a0c1ac910706220d1c6a28308a20f36141ac910721e23274869849f1b0d441e1ac8317062a1c4c6a2830918523be473e81af21a611b48c74c29a292199c75051fd85821c646c28359193647f4654830f062e1c4c82c8c290e1203d402a815b02761c44294910718ce4522614d12701ba160483651fd856e43c47a3814523fa056c3848053224d3a1692d870d246e135c16e8da71d0a30a28fec14523f930a61ac861f1c3a15fc2c08fbb224e1c6c38c8ccf0e1209cc0dc80f5197245aa92dc70d246e135c363835924b6365c6d38e1d1d0a449c83e861f0e121c6401482c104aa337292dc4cf0e1a496c24f86c30d721a4426a84c7231e42dc89b867b0d02121478d8709185230b41cd80290e360b34167910524c636747358fd3182a37d45f88bf71c0e3372931c2c10b021c62882c70d24b2367416085810e31496e91e868b06b21b0c35c86c70d221c3491b84d709aa131c26782dd035e3be492d8d97067a2fa4882871b1bd6498492c80f7057a3f7a882c70d059e496493080310052464c38c87090b020e4c7d08683090e441463d8f14a4c31c346ed8ce124bf03bc878525b8e1a369c70e8e85224e41f4384871901ea35e292cce6b1d663f52704cd811f75382e6678e0a9d270af4735523d8e1a48dc26a84c7099e0b7424d853d1cfe42dc91e815a9bbf0e6c6ec52519cfe056a615cc2b0e45382e6d380c11f753a166d38bed9aaa0a047dd4fef9fde2fb47105249949a447c52551aba3561c4a6f0c67b206331cc33f523786b248da5d4c275050a2ea286ecf470e1940563898c650db6452291bd237202a0b7486e830b1c9e2ed418190310e16038c0d4849f213206b46f092490e36135426384cf24063a447428e0b1e6243547da805321953cc638580a90162432c6438baf1c1d382e7058fec9d0b038c924871b206248dc16e90dd176a3a443859099098e492c8b0876f1b5a383c7da8e8501623cc286ed031202a038c91b81a924921c6c26a84c7099e0b74386811702361c2c07181a9093e480c02c90d502b62e1c86e92511c1e0c2412190caa1bb1c2c5db90cb2406383a80ac70d202a378416090dd0e31405616e9237202a1c646f090dd8b023ce280ac255060537866f0849b09aa480c80a80e324921c6c8188d8505ba48dc5da8e9118ee31ac26a90190e253a463858e9121960a1402990dca02b378424d8d8505ba48dc1858e4f176a31ac818870b24921c6c07184d5098e133c84c8fd505ce0bac80a92031bbe38cc7c586d90e263a4409b8275050a2ea47104ddf8e16480c2468ea118e6377c8a490191e963a4c8658e90a02b492c8b08ea1059a0b3c80a8e009bc3361416e92370616393c63592490e36038c26a84c7099e06b484c8de11faa06247048ddf24964522704c1930cce382492587049bc306a424f8c7724ba463c60b9019191a1c4c6428de11d4140c691b84d5098e133c16e9031192242646f7849f0312496418583031c9e09547ea871924b631ac720925d9e36463a92dd23705ba496418182550e321604648849f0cf5496691b8c91093e0b746ac871904aa3bdc386525784e637028fec05502b540c60719031093e10ec0d45031a4921c6c26a84c705ba40c492591fca4ab09f419b524ba31a1dbc8b751fda13236b42038484a133038c29a8e899df206b2818c4d5098e12142038def1df21ba46d64e0b8d2e1c4c77c8dad1f161a0478d8e0a9e2f1c4c36e8f16a493038c26a835924921c24818849f093606a25d4ce71190e1c4c05491ab8db214846d65249a492133c26384d50d320d648d587111bda038c5d481a9035a3a2424f90a71df23e2c0c48df1178a352c84c4ba981c610ec21f8ba9178a493c70751ab899e131c26a8ded01c646ac21d843f17522f149278e0ea3570b7426784c709aa49241ac8ded01c606a424f90a7035a3a246f88bc51df246ac0bd815b23fa1c328d5cbc523561a643749099978a) (q (ReplayFast.packedGroup 6 0x4a542c08718a52b00c412892510e1e038494a92071d5634ec66e8708a523494438785810e320944947870d01c2494438792910b021c64018825104264a4c1608fe71c0a358c1ad92951f620a048ce92071d5245945dc9063037a1c22949c70d0b021c6416092510e1e1c342c0871904a24a5438680e12526160438c803104a2084c7f38e0506b60b5c89c8d630c1e0a048ce91e7231a2ee4706928d22e21c4491d8f8e9ac7494438780e125221c342c0871904a200c4109835b1ac64a3c1608fb1252a381466c8ea922ca0a048ce91711f5e1c240de8bbc9ac7494438780e125261c342c0871904a200c4109835b0c1e0b5c6b192951fce0a0470b919d17722e7c8c6833d17d22f347068cf722e20c8c5c78ffc9ac70b04386516599b20f147554f098d223f0a5e5ce4f0d4e0c1279bce4f0e054a4694885810e314a462bf8581042609441ad92510e1e038438d827d053e4a4419e927b1e6e06b40d984ff09fa1c3492c803105820b4c9478b7b214e12145e790571ca93cde070835b0e3609f4948927b067a0944109829f24a21c3c79b82d3251e2f2c242870d199e094492c82c11776415c643870b009a383a5e5c25101c20a7c5e78bcb1e121c6c7da8fa9226e459279bcef901c20d6c38d827d252249ec19e82d704a2084c14f929324a21c3c30785011e6e358c6a191670e1a3aac3898bcb19b2448436f8d511a0214348c751218e361c0433986651cd235448178ccf22414a461ad825101c2084c38d827d053e4944387860f0c3a18547198bcd25220c9c94481ad1e060c2427a85010e1a1c44755803120a20274384919f224d4a2627f9288a5230d6c12880e104261c6c13e829f179a38cc94992510e1e183c92a9167252206b429987030e1a393c92c52919c663c0c937870ca2cf094427a85010e1a1c44755803117632ec47c7809ca5271c3494985810e314a4e160929306aa494438780e10b021c641288213006238142bf871b04fa459c0da829f252239ec27a85010e2201b404e52958c3a185489387090052337291dc57f036a1c6a949d29320130b04943529384a64a4c1aa80e120120c3417387110c3a48ec2bf871aa4770d5413e8de9067a1c4c1a2923aa0130b4c16b825324a21c3c1aa861d0c2a03842c085870afe1c6438d8cdf04fa1c2414f8d3b224e39ec02690cca5270d54928870d2526402412980e10b02161c2bf87190e360b04018913924de459c66f8e0505ae1c240da8d3b16f54a4e804825306aa494438780e10b02161c2bf871b22ce1c34948c719058200c49378e0505ce06d438884f316f54026928870f01c2402494885810e314a46928870f01c24a4494992950e120f14866870ca52b4a54129802b19b94a56160870ca527094c928870f0d164a3c7d8529184a64944387868b19b23ec4947c70d058200c466e90bca0130d5427a84ff0e22064c0d652438af61c6291dc1ad0a3e441a945c2d502b549462bf871b04fa0384928835b2516094c2c382d50b021c6414f825301c206b41a6830d05821c32945c57f0e36160438c858704a60d6c94582d524761c2c82f9242a477160438c923b21630b04386524381c21c2c13f90d5053e2ef48b8870ca2cf09bc147829ea4770b5424d857f0e361604129928b0e1a42dc66f923b1b694946307925122ce1c0c1ad82d51c9e094c18692430e1a334e24f82c119a5459e1ad928b0c3a185407091670db20b547198df30b020a046aa870d0e321c2c8588fbb219a0f046da516786b6094c94587131c660b5438691670b02161c2bf87190e360b04018827d22ba0c347f3834317c6426e1668c8aa487490c389835b01c2183c92881b304a60b5484d8f1d2011426e16a835b01c249440d992430e26062438881a904a64a2c30e909b0606126c29e920b09e2026c6d181190e19426e719909b0dd20d6c07092510366490c38981890e2206a430c86a709f24a3c369509b86b637cc13e857f0e35490e1ad92431c661b646f9827d0afe1c6a921c60f06b6494407081a905aa18743818e4f1d361afc24d853ca4a30d6c0708ef903660b541ad928b24a23be407081ad0a421c4c2928711245a127c24290a71aaa490c386525181c24a2c1ad8ef905aa49440d64c798e2631e4843909a9c433e3c5de8e20a24344847d4528f8c3a19e429e528d8d4e3c74381852503594a2e30e861521494a2689c870ca50f160438c52859c9e361435d830aa5071c447c7903ea0bf092c142905e9a8b1c2c7dd8d451c054a0624f848308fa47b293fd2370a7949f632c871900621c3293dc49f093606a25d5c2e1175535a666783931ad2383a93cc70f00be440a93bca3b1eee295c53552759b0a1b0c18152738e16015c7074dd78b86375a938c49b0a7935ae2788d6a96f7026c5bd809ca4df095492c526d816248d283bc71313ae336c83b4f0f8e16179c787526b89563222710c3191c4149a671983131b592f062ed8daaa00b333c1c9900522ad48fe719923e9b4336846518bc0a4cf0c5419d52658afe187a703c1890d4e1c4260acc8318fe3f6a931cb811c4144166428fec9a8b17b477e4eff999e45141cd87091dfe3e928f7c2730e352ef65e78bbd23dd441e29e849f036538be21f905c9d03066429887109a7734ec38752538e1a00b49294beb84a63cca5cbc029013547a666791e91afa12228fed1fd1d65) (ReplayFast.packedGroup 6 0x1a9c919917c9f073e0c5de4ef19de22e7a8ffca5123fd344e2c08d129ec343247b04c3f987e358c8788ed29e5f3cbc0ad4f0589e63c12976c0f524a5443e2e0843719d5385e2c091211c8219ec228902b1f6534be7779120a27f1c44735913f191535a606c8d689a6334c46978e16a09725448278f7b2096467a7f7cfef19153b8e1c58473090d32ee292853ca1d743ac341503981de40e274ece9d19763b8a8f5c6df1d453d2e24690191e95400e16b9002a05719d48158e00a2eb126c8ba4ea38a523a8a7afcf5f173d439e03990e699f736349695003988e400c67d4eb79d6e00c4960804d23d5326602d8f8ea15b16dc8564f859f0a32648878a6ea5971c6c53c92caa5d7333c1cb8f990e353ade5d08ba300b642aa84ad0950e113d2e7a58eb69ddf160432a867aa24338047204f75995e3b6c52b8a6d14ce34c47ba8e179c2e448477752e9a45a45142424b818e12015c5c052e78cb216043414c7b8b0231ea972ce63190e403479f52e389121e1c24652e1891a14347d952df8d163ec296ec5d70bbe3222856c5e121594b6e21d85e9072610aa96ccff720314b5e2298cc29f233e4438c50df9bae16fc86f51d38e1e11448e952af85b63cfa86ccda721b13d7e7a98ef0a487375c12a92430c4d3d9e68a8f671ebe4a247748a41255d45560159154a5ab17949324e259c4a1c42969c6d90ddd4b462da9058a59f170474152cd8e3629e48798f609f43369c30f4c7b8c9a19f268bcd1722d13e462c08f9118f63f167e287831f414b2e84b8f60a55f4abc950503b8e1200c48c9927d20761c628cfd19f1ebd4abe9578caca5932f1413b9234a58f1a9c3814b81978a383c13b8b80a58b1bec31052c39b4e480c70752b99ae24ae2960d07b00da42aa95fca711db14af60948c8aa57705b404f4f5785da3d5a95cc7010dfe1b5c3598c88a56f369c1408626a56b35c489751e99c1e418c8f48712a56717943774b81a0f62e0485552b1848609347385235972e00a4126923499df33bc3105035a06a1c6a957cef31eb13dde7bb8e16a55b34547af52ab805a337285cc403217233526d2c1c31b4948969128712a35303748d44cf1878a0f046788cd90e121c6c01c828901b2383a871c46d21c635f2954ce010e0d4a9e8048d20a54b0ce43bf833aa2eb10fc8ba4b87970e37ea951c2ed047e0c12757cb571d5d3f867358ed31fc1349e82889511a4d46f66468d51237940d622b9034a54332bc52b8edb23ff29c48ff4d079a0e1c2294fd289125e413c7b351ff993247fa805ced320154a767ba9120a53737147bccf7919ed4a6644b8cd511294a5e6939050a33f323c68a4ebb85ce0c128bdcf67251136261738d889a43361433d5205891a14147e85151a2921abc8a85077805a3f7a678ccf119b20f0406e82811c1e333c1ad927b0afe31ca62dc1930e22317462d4cf1878e0edc1f28cf098b7316c6ee504fa09e41da76dcedb240945a68b48d209ef7413c7bd5295a52a45ea88bd295222d34568b48d1499573b6c6554db99db636e2657cedb195d349694a8d249ddb45a48278eec9eab3b6c7aa4ef3a09e3bca665cccb209e3aea68dd04f1996346a828d04f13214a2676d8a2ca2434a5454d4ccd999a252a660ccc11241459e666894c9ffb413c4c94b8fa09e265267bcedb145d2e7e76d8a309c2f4a5454e4bbda52a2a7a91dccc1123d45c616b82d51fa141c65949070a51b00b46ce4e99946e157c51a504781e203ec6455173a2e60c22678c57f221233c42da904698e719fc639867aa063127c8188f1898e731cc73450fd8c46396462d8c88a1b7127c86d4f4d8b82172477b871899cb48b407a8fb30f1e3f4293bc709037e03ec7d24f2b80a23caa7fbc45b08a632327b0d295148a290452d8a6f1f0632647b08ff7153a492493b5027a04e339276ccaeb215247fa7bfcccb1982333476d9169209e252c7ae89951356324c68b8d21124224c44a38dc31326269c7b88f531de228c448d892f1286349c4c889a31ee637147bc8a2f223e3aec7b28cab1fea1c246478d151ebe3ba47798f7f1b9a3d9c5168a4114aa29c464c91ff14a228ec6578ed9195a3d3487e51ffa52a47fa8e9d1d30e1d447621d853c9a5f3b9c69751ff94da47fa748cccf072e3a4438d50f7a1ee1c62904c68118323802665cccd12a2332a666ccc1124e3332827d04f24121c3a76dcedb0e32447474c871a9773115c3488fb09ac73f7c61f90f09b271b1c2e1830899df17d46774cc1998245a646d80e311b13a6674c91690e113a7e38784a123113ad638c81b9056a3ad474f8d93041600943904fe78e1e0f047d84eeb8dd245ba5bcc71309423bf46d64d079a0e004c5bc511f948a296452d8a4b223e28fa777cd0b1dde2bbc7754e2198fe323287cc69708be43e2783c0691e0d408616690210cf547762a491dca2cb0b3424283970e354a3e6c290d2a4a30e4c948c45b090930662428c1909114a5654c8587152d473615e8711239a43c2949c2530e1a0d74949929525224944387861501c240242c0871904264a3c0188e050afe337438d8709036a45947d987970e220384377827d0db23e2c14f8713035a48bc27e8e2101394a4e94892510e1e0b5c345835d0e1a44e49434eab9df23e2c3815295a5224944387929505ae1a2c90d85810e320b0438652958e1a4a541609286a52b))) (q (q (ReplayFast.packedGroup 6 0x3d5c91684550e1200a402b8d9d175a4aec1824bada5863d5c91691590e1a2e3c27e84550e1200a46ce84bb09e21c4427f8ff304a6093412a82430e3246fc06c8057014605b41858335175a33548d54f5781b24564961870d171e13c438884fd09fe126c7ab932919b2013402b805b00b21c2487c8303060a3aec19583351c9e0bb48fd90ad0e3200c404e816302d23cfc72b93090bea33ea856c30505da45648569101240643a48709314a3f744dc8ac50f9a65233648ac8f5700b23ecc02b870900b6013424d8ff304a609541218f910e32383488090f9237e09d490190e921c21c4c2908d7d095247ec7f45329a2b24b0c38684f10e2213f424d90cd0e324ca479980a10e12432c8805329a2b24b0c38684fd219a1c6427f8b8f2296126c7f98253049a46fc99487091f22440414491e89eaf4564961870d171e13c438884fd09fe126c16b84bd263647cc7ab8ff3049a095438c91bf26521c24880920317523834026827521c243a48d552c381b21c349619325093645647ae8f33240e1c2486684550e32440490182891c1e435c75492da9ebb4b0c992849b22b22e3c21f92711cc606cc7ae84550e1241748ba85e90dde367c38c92ab20c619fa6cfd1590b023904831d03118fe35428bac49b22ea481c7075175a2b2333c01c8e1b18e5417619a905d06053d768ac843f24e2398c0d98b8f19e24c9424d8fb109c6429c7cd8f5d240e383c16a90b702b53d7621f83351eba387278acc211e294b0e386932509364564961917504a609546eb92070e322e3c2c091bf20c648b422a870900523f7c639903121b2367c6a850638e32126c8ac93290e1243e47c89018a2eb45d4961d32509361c4c7f992c304a6093412a8243240e4ac438c8581237e418c5e290d5232e369c667871b1a3e12147cb80a304ee48b42a18c871706373a961d32509364564678843f258648b422b845108aa4b548908718a5ab45647f98709005249c4389824f047e092496a871b037200e48fa8cb91f9e3b0497252c3887e126c049825304aa4b0c96787189bd742f4242532581b24564345849b264a37ac38653258e1a4c948ac868b05ae126c5c78bb50a42447412a87190b0209346c4845518c61c24738805726422f126c4d159264a2e3c16b868b0616393c2908d89093614f412a8719087e49fc88e8bb51fe61a5c99393290e1244047c892031afa3afc7f68cd91e622f126c4c699094212ac3888d8923854ca670f8057178a383c5e4923498c71a2c16b830b0a42393c26086970936318c6a893291b124c7a994ce6d18fa39026f5c2d71bd54c9699291590e1a1a2c16b849b1bd73bdc93a8deaa64b4564992845109364ca412a8718a653456434b9120a64b1c4c993915909364c9438653278936121466780d904a609546eb824325621c648df8fb5178a383402b827522021c22992d2a726354c8e69091f29cdb39b4388502988aa40a2990cccf18e54c7e36c8c28a63b33646108fb2a19712146679159226e01cc03690cb1c1d35b66b68710a6370b5c3458302a633327487853178056337298ac7130a421c4c1828ebb1c9e470c25591aa9f8b3f1438c51bf8b0246fa989c6590e3243343865311a46a1c32927c709178a493c707530f9d821c4a986c03101354c2e2508fce97bf0c0c5ef83089a6b4be4820848aa52b4a5469a5071a0e234d2682cd051a694c2636c85210e0542d66468e0121694c1e9278bc4a60b4a3438453038cfe40c479353019a0e322a97fc94722cd330648d8cc0a49b090c9264f9584aa3e5297ec31106794bee7a38db4a37724ec49c91bb2579489e1669226a2b31c341ac915925d3036493d515981b21c3c02c82d522b24ba43844fa997aa3ea47da52f99c023c6c6108e78a5ef3c8c09d82eb190e09241864f23847e3c8a7d4cccf09093b86770870ea2ab455438d4d9f8db61bba6c8c7191756364464381cd1b3d4ba69748db497a32f447d452f5a28a4bce93d8484a02b0e5c7fb848aa2d3121406c91449ffb49f47ef4c85990a1c1267ecda704ee0a1c68f8cfca07700a481d4edb9afa4b8a657ccaf1db531b6242848918da35f296cc7191f223d0c96c4f918e3219347c84b8f89364a9a726c0671c9933de21f920a973f45cc1858d590e314a5694a9070977b250c6e491bb21224ab27aec5c5233134b62c08eef21f53d6e16c8302a1ff322c15a82e306193a060c58e810daa43fa74ac71105da3a541824bad81362edc7d78bad1ce13fce12b8ff2a2ab45543844d2585ae3614361830a9a17342c94e920da41a34947ad5167a2ce34b2666cccd1eb94a268b38f5c998333044994d1d998224c291dd23b1261345668a8d1c9efb3df49444d339a662ef2659ccb3173d32c66588cf69a5b34b45c74f5d9eba2e3a695cd2b1ff9370e6e18ffc9a3334648b44cd58e1633547d752c38bd24b0a883d107035936261a98d889e0b3c1438752eda5da1c3286fc5c521bd490e1299242a5d70e4c97551a9a3521c2a6c9c2d71b253a461c98e909d57064c7554bb997721c3a93fc4cf24fd37f66fe870e98c7318c80a52f1805a1c32894c6092251360e16b8d82a00731bc801527585ae49d282fc05b20bd492e16b924a9d97369c76552ef8ca619ea828c5b50b76322288fca59223e2932694cd2920a1358e6898718975343545d48e0ea03b35c480e52339ae2) (ReplayFast.packedGroup 6 0x343c4588d17123624bc4a4916720220c0c169870b2532323c9568dc91a5626b416a89991996362c7b789a71b763dac65580d91e661c245d68ca31b4e2d541688ebb060a393c16b8b451c662f5418a8bcd06321c0c7d78fb51cd62b7438989d70bea181466c8ccf12a237145758455209e336c6598fb31cae32c47748cbd25ba2914779919323c61c6c7b48f591bb601c403780371efa04c49724f5d9b4e393c38885e30bb6179c38d909f067638cc38185f51ae236ac64d8c8706321c4c7ae8d9ea2eb3bf48ba509f85d61c3416691371cd6322c38480f100523672910d15b25860c0c182832b05a60b5c808922101c21c2c3868ea91fca449c96987090dde389c7c58163213d4886961830305ae1c3489387090dde00a466e91249baf0d6412a871904a6375c38684f10e2214e429b922120ba16048d592150e360b3416791370cf63bbc6398e6b0e12193420c8029201636740d1922d208e40641758d390e26349491751ab84aa1c6429c92210b02369c29b870b01b246ac38d8ec918e546ae38580d90a7248846d382550e32090c29b85810cf631cc777864d199e49cc8d587091db61c4a82ec53909e21c44910915b1b4e1c3419b82f720b9456e961915aa443095438c82531bae3a0a6fdc719006209546fd80e11a161c3c27884fd0e22488404e4dfb8e32369c29c83591bf644e489f86d122b249e431287090bea44aa6fdc3590e32095429c853705ae0b5416983290e1e13fc27884fd24de1c441768dfb23df036413b8bac9bf71c3c38c8255058200c46d38dfb19ba449c3844dfb8e161c3c38c82550062369c3118e591e4217c46d58fe51bf606945bd839b23dd37ee176870b0e320b040188d791bb648b40b381611f66427c285848ca0bb14e416a870f09fe1dfc93783051d721c646eb905d1bf60cec6d391fa9bf74b0c8df870aa0bb0b5438784fd0efe13fc9378719060a404429c853305a20b4c71983290656417438580d91bf639ac18b8315190e38ec70690d723f6160464d8e6121b200cc6a68d711b5a12ec6224dfb85aa1c3c27e870b01b20b4c27883291c661dfc27f926f0e320c1480885330a6e37ec0d18b871c960c6477790f9229137ee38580d91bb646b4043808f0e2637ec66a84ad1b59417695282d50e1e1dfc27f8eb924de1c6418285810876375c7198dff20ba0eec18c900d0e264cbe6088f1107ea45d27b3c7132232336c7b3532d8e1e1c2c22a83931a02123c2858e3ca6571154680531f8506321a798c27306814c9e6a89018a6431c2c64485db230948367cd8e76a33f3fdc6a892790e113dce6498d171a3a251c6e1891b125e250c94b89a91b763dcc4d989a51de6444c8cf4f6793ae324c68b8d1d25fe251c6e189ad123624bc4a1929713523dc47a98ef11a363d947aa89a31ee637147bc8a451ed2447c38889b52226413c6478f66a007400c6af51d9876a47626a3d15f1a8d325e3858efd192d3d8e7208ead0e32093c66f529d8d8e0c22773d165066d3dde7bb8ee7253a3d8c854920c9dbf1cec69f4d0b9a160b541ab8edf0e16126c85b870c9cf70b346ef871a9dbf456402c80db04a613f427f809b0e1a04648f94d0b9a160b5476f871109e236d276fcd0b05aa0d7476f8e9b04a639ec27e80e10142058c0ad4e7b85aa36d276fcd0b05aa3b7a685c35d09360164385805f0e120e4c94882d51a1647cc02c870b00be1c241c98d8509364822685cd0b00b2017c384805100ca13e435f86cf0e2239ec7958ca10e160e4c16a8e650e2610ec6844e7b84e2126c385839305aa39943898e7b2642161c33d4e7b852239ec29086ff2522350c793532186ae094c070829e9a170164385805f0e120e4c265849b09093efe7958c87028a3efa676d22d19b233b284fd09f0e2542361ae80e103653b665358f771a663b64533908d1a15318e089809c9b1343ec32a8682a5cb4b3483852d58e323f047db81bb232638128e2d1c50e2241343864dcf820a1c3268fc7090052003c6e8519787260efc71e4d47a372351a86ac39b0911457e23b915ea23f291488f4f23856a3c8a89fc4ff22c70b048b14c7598ce3184632902d0cce3a8493787190b021c1463a86829d831c4464e84a90e263b0418b8189227d418e282850d1d412e1e38882d30efe3e3c7068c8721ae3ebc0898b86a023090c8084d9f9dfa30448bac4ab1f9141767f98243049a47e46ff52db8e263bbc87c9018a1af38e470680a29933026c64c809ca483333c9204bdb8e1a3f7c6ed8bdb1cd52ea61408ba89ebb1c4c2908f11231545b60a2916ca64b48b47ef4ba99b4e0a2470d8622a3d348dc27150cb85da0c3298ac2d705aa3ec2901c57f0e35440616b82d5261533ee16a8fcea33f467c774520b887e1494905530982da367279fcd711c26188295ed1b925793136626870ca15b336402c8fb09fa70f7c7e951c38e061b9c3134e3b8052397c71d8f329f2709547c94e258e223e3c6438e291c4a3f42742c0f31d0933a672784ab094233a48e14e4d9b4e17942f48e4d0e3547ee7f982531d0543e63338c7a9ce31bec33f51aba35639c2994c4a50e2146ae02d82851c1d39c68708e71009a2f1295dc2c10e31407625484ab20392eb670690c6997b3edc6228cbc9eaf333c24252c386b24b0a95cce012571439e8738710a587456496184fd09fe13c43868711171e)) (q (ReplayFast.packedGroup 6 0x1e8438c871122b22e0427982551e692e063888713170247d48ac84a118d94b5e7218d9c98db03643d087191b0a456463692d705ae3f3c66c8cf10f123e4c3844c6d81b219e438991590c9606b477c8c6d08aa3544384910500ae103c06c918097031e8438c867922b2375c28f80d90a7a2e048808cd90f12104c3849181a30215fc38d4b81a2b2361421f92d70c961c346368455199e105c5c052d784aa0c0a8fac6730cf21e8438c870d22b211548fa8e6f0e35439663e90e49d8f4bac7634f6385a63d8c384913725c64b5c8ce84751a5a1c627b1c2f50e1a337c7b18eef21f21994993519d849e083413e835b0e1603748ce8bbb2352333c01c927b1bd546a638580dd23523ed45e78e2aa42b038475451ab9df214840d751a3a5da1c226cfc5e91b3d417682e91590d160d6406c91a325a61c4a82ec5e91b3f1c2c06c870b22b21a2c6cf835923461c4c36c86eea3c73ecc66c90da9b3f1c2c1ac8d9f01b249ea6cfc70b01b21c2c8ac8da70bca1c6c6cf848508aa1c2401c80571c1d367e385915906b2369c2ec85e1199e367c27a87110e16468c9619159035a3ed477c8f8b0326478a6cfcd9f0e15468e96191a322b1367e8ac868b240e4362851d27921454b961c98ff709093ff66c28ffc98373ec460d8fcea3c73b3484952dd81c63fcc1f5809a9e533ca41a14cbd9972321a678c3c119e1412e38585e9241d3f9e3878fe71f6233c6678870aa2cf459c30f4bcd80ae3e4a8b3c5bb2211445e8b983090e32170c6754f7d86b206a2739c5791ce532ce38c8a4d252932ae11f82bb06194b6e0c981aea4c70e4c7fb8486a20b44146d64b85970a498a658cda70512449a96ace5325a9418e38585e720d142f679990bc9c131c2c1cd8e08a2bf1a8c32786d298bb317462f8702a2cb3aa47d84e698e1637d47dd4c638b6616e488d51ad8bea18348954ef59df235d477e871303123f625f7cea717de3f027b0c71b14f23d825d6c2d5133141e644b9079112942563848453212942be1bf90aea3ff290c51d8a5923fd485e52b8a55249228ea879c02f004e43ca68cc70b0bce15ec1cd8f20a3df39648c2530d8bc645d2728c06d1ca13ae615b82eb1d712f6e3708daca64b1bec72051479b4e0a0c8a351b5a1e246d46454dfb8afe19ea8bac5b71d053d7613983429baf375c3864f4f84863d3a788cda71c661bac19e52fd86a24bf26ebcdd70e1e45643858537216e14e46eb870f1e22456c16a90a51b69342e8ac870b0e1e429485b8db49e23375c38782d522b21c2c29b8359254e3c44685871109f20c0c12a92790e323d743844d0b9bae1c3c16a83590a6e14e468592a71e224564385927922ea1c240d28dfb264a37cc5f491590e161c3c85b8bdb011236d2992cda70ede3a0c38d8719072a00c499284849bf7375c38782d506b214dc9538f111bf645e284dc2cf213545d66eb870f05aa0d6429b92a71e22456438592790e1245d46f98e33261a1c647aed2511c820e4c7c88f26a61b0d646eb870f05aa14e4299853704aa44e418686bf0d9e140c17387030cf64c3430090a4a2eb375c38782d506b214dc9538f111bf7369c6eb870f1a1614e47418dfa9e231b448cc4dd78e1a375c16087190a6e3562608c71318223c448ba532f8c4217d43898dff1b564cba910c2c10e3215f46904dd789fa13c44da871109fe2d1429c85330a6e375c1ac901106060c1475d82d705aa393c16982d124423d748f78d191c660c9c7508703242e2eb438c870d0e22199c33285811dea059c0b68e6b062a321c64d91ad01c2318c84651ad9d0616dc8844ef59c661c343888ef51bb600a43848f43224e40bc06c91ac9deb1c440d181a51dea3e3c64390c716fe36a277ace3306323bbc8174bad8e1a00c45d68ddb1b3a06940988133245a02748538ef4975b05b47359161062a38346438e510bea44ac384521789fe375c1ac83050a6613c4388870d1d7614dc29c84fd06062d144da901105ae0b5416982d124423d748f78d191c663a841759217062a39ac6458c9d0cce2eb438c80311bb606947648e68975b160470086550cf5485e7c78c871ca21c2490b80d9175947be29b853309fe13c427e8dd706b214e438883030e1a48847ae82d3202237ec8a3871b23de45928a3c27d04e644bc7419147190d4596385857d213e0e6c7dd509f87763aa41e780e122113466493870d254a3464385909f0e360e6c7dd84c9090934664cc904d2476254494489ab1996362c7b792a516aa0bac727911310fa343c94c80d9175a3ccc64787091a324b8c89b8455123622c48b28f57090a24bc5de92ad1916383c72a8397129234ac64e915f19b202b45e98a79134e24e47d9871313ae413c5308dbb1dd212ac83192e11ea63714658907125b63bcc3818cab196629147008a4d1eb235c47b485511efa3e3430591169ebb2d5418182d105a60b544cc8ccb0e221c3475d830505d6393c16b9011209a249c91d911310fa343c4da8b451b4e3d7438588b1253203645d68f331a2e323c384891b255a24bc6e489491a56459c4d689a71b1636ec7b78f6b19562f3495292e312a2115494b91651eae12144d18c8b1c1e39541cb8f8122be33640568bd314f23db482589390e26275c5308cb319623ba4970907125b629147798703149a3da47ac86051efa445a5e6c70d209a249c91d911310fa) (ReplayFast.packedGroup 6 0x68c0dc802d1c5a39ec167876f19763bfc65c8cd9262a0cf4292900d0e2239ac8098baf058236525d7c5810e3200b45df8c87175e0b0466e50138a4a404c83d4cbb8e3200b424f80f5021e045c8238d9517c641ec19e82d71976477a83dc525201a392c83d8ebe9c5b160438c802d0afe1c6c0dc8393199e127c88e85871e5a38b4141907b262a0cfc292900f24ee3f8c0878de5022e411c8558e4a9fc71c4438c802d037232e47f19061190e39ac5d990271732409293bc7110e3200b40dc8393199e401493b8f8f022e411c81f90ab97c6365283dccd919e23e9c83d8b83215549462c08718a03f407c8fa85810e3248b46eb849f25561c3c8ac8d110e1639fc88e51f584aa47d280fd22d093e407c38791591b461c2c02f87090726494433f8de11e4d407e24f845708a2407a6cbcff31b2d30ae9558718985b30b46154c01a5861c2c7548ff31b2d4c0e24f930297d31c3c7958da29b2f4b0c385825504a646fc38c510b9e46442a856d0ad258606940d3857f0e36386c0d18dd7093e456416b8d97067a2fa4167870d180233c421f920b220e1c448068e6b23ce1c6482f8f8f1b52399c2908712a3cf19648f84c01893e4b0c70d81a5034e15fc38d82d70e1a463460091e71bd23adc68987189d6f3adc38886a70a4a32ec3068702a15b06946eb9159215a419c98a8cf10602026c2c092290e31419e6eb90ad034a386c24f9159090a429c8b48e0f0e12106c7d884e31f36056c07a870c9a93194c6eb90ad034a4c5424f8485214e19ec20d8e1b1c1d3006389849f22b21a448728d431af945f60c9818b17012f2638687110d4e456427a8bc922fa300424f80d91a92419c3694c01a2fa2f2438687110d4e0d648ac84f5170230043698d850936313406c853d19ee324479e848522d22f1491a870898031c3406c8d48a2fb1c448ac84f5240d2f263868bc90e220d648ac84f501b206a4903849f01b21a9c8ac84f51a921b4c32993130cb233c438c8fcf04aa128c7008e4922fa300495585f524012f2638687110d4e0d648ac84f500b22f2406c81a91a921b4c329864b24fa4c4c32c871904aa02941eb903d183e130c7008c8d190a463a5e4c71100b21a9c8ac84f517921b4c24d80d920cf33dc9894bc980b21c3406c8d48970303645c04c578c3e315c3104b8197020d645e48dd70352127c24291590e26419c5e48dd70e221c341ac81a9093e3a242798b810942333c78b91450e1200a4799824d178a48d49368bd504ee36b46f99273231a106c9704bc5999e033c5e282891aa53c5e66791590e26419c5e48dd71e2e1c443868359035a06a4098849f1d122e042508cd900b2015c7d9870905ae0e4c1cb92eb0e3602f45c5924b067a3b9c6d68fa921d249346624bc9a2b21c4438984a117022f2467891e924fe1c6438683591e2e45c493d84851d12493c97a90d90e122fac9674bc986b245643898b810e22128493d8485199e493c97a87091792106c7864bc9978a383c5e493109e1b4564388871309422e0475f91e906b249fc92792f50e1249ec24290d90e3246947868ff304a63a0a93fc7130e222e041ac8f1722b212848b891390e19493e66c80591d7d3c5e1ac8b811e2e493a736d3130da5493e93d848ca1cb126c2464f178e22456427a835917021c4c2508f1721ca35f475f8f050d56192c66c924f1cda126c6818f1b090a490470d8684a49f336497481a925ea1214853924ea1cb3c5c388835917021c4c6be86ab0c9649ec872927f00b245a438450e58c96456438884f506b21c4c0d690e50d0149fe033915909ea147c8d2927f1a064b743694f178e22456427a835917021c4c25086911e2e35ac27191c700b2340c24d841322d212143848ccf260e490278bd1590d2213d425084e3238e336497481a925ea1214853870908364c1c93951e9a3d23afa833c35901b24b0c5c0871320ce1c3478b80590352433438c85811a953c5e96191590e221c348338b810e26128478b8fb319b2433438c85810352352e24f8eef1a953c5e96191590e1a1c4c82e8b8105ae1a5c8b187190b0206a46a5c49f20624062833d2c320ba2e048ac87110e2612842798f05238e48dc0d682d70d3206a47448b9f1c9e3b3c8338e8f05ca316c6518d4b1e2e3c1c5d48faea38f13cc67884e29e0b33c4782524f8836493a5c0c359170130563888713094230548728d5097d700a402b871122b2094c5f580a5061213cc1eb91c6970303645c091590e221c4c2508e8918da49ec8ac8d51182a19fa636c0d9170249ec6f04dcf9222373c48952179482485a744c51f1d113cd670091ea970303645c04e1b8512386a5c0c35917021c4c38891590e1a3cd424f84550e1231b463f81ad087e340a63fcef918fd31b65e691f58b021c6263fc4570e261c4425084f30d0243946a88c7f22913cd68ac900918994aae22a870d0e120b049554c1187763042681cdd71a0542f606c9159217a1c328c9d193070133e63888713029233e269acd351c014cbe6ae932e99fb0a2467e4ec189463b0297bc2b525ed2e7e24f8b9e9f532f1c7d451bda37a1c3a7dfcfbf0e1d304661a8c10a35b18048d64cbb9bae32ea7a6c5c51e99489e1399226987f30fc3864d038936340a938cdd724e142e620090b8a483038c9204eeb85ae3baa6b5cd6b0e1d42fe85f915897e731f45f94b8186b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac31080e326353cde3868711222a334c8f883591e6e036498d4f37a0ba0d647468ef91f160b54377830b0c023cda88ac70d25860d6474680dd035a419488a8ef91f161c4c969905d06b2181466987031c9e094c18251f18e22127c1ac8e8d23e21c6c95985e50afe3e2c98d80e3224947c6386905d093e456467883591d1a47c45d08ba305a645ac38c8eef1c2d47c685f8711093e41741ac8e8d22b247c477c917d1f1606840c486ef25660a2438985e10bd2383c7da8b7d1d9a42e46c68d7121423fa465090e31c9e321c7778b9f17a61c641999152a3e30d6406c931aa30f33c425091869da313cc7684e8d86b2456434582d71d1a1c648b1870c9d1b4b0c74680dd0352127c129927523e13a369618e8d17021c448ac868b0d2e1a6416b858101b206a40d6906d093e2e7c77c917d1d02361493a92850c9a39049818c8d1aa22ed47f98ccf0cd619b48158c17231e470c7ec8d611ae21bd42fd83d9193635fc1268df50722438438d4e8da5863a3406c91149d1b03647464c2da08e3672746d2c322b21a5c34c9065035a1c4c77c8f8b1d1a3a8467491f708da3802746d2c322b21a2c0d482d7173d318e6619120a13b1a9438351db8e1e399439d8ee0a32f465c3854c0398061a2c8ac870b05ae17a48ed92790e1141163899045213a1c12822c7131c02199423690451d1610342434bff9bae14f2601c68b22b21c2c38786870d120b5c37686e9214a36dc93c8d3f1a1648b43848f9b093e126c708839320aa300c2439069184e2ff45ff8c630e263b843888c551ae21a9c82c8c5d1d1a14bc8978ff30d8a3c6c61687191fa6458262ecc5d212531560c58351035d318e708870b0726121c5fe8c0307f63bf42848fd718c6424c35491e106a24b6c62a92310e22119c7ec505586b6361a695cd2b19b6250a797cd4325c9415e38c824f0582415a89ed13d0e1d434679590d09ccf15ec2f3861ea06f127c24d81aaa147152c34e8f8c9a4733c48ac870b19b20efc69152c181b24c6a8abc10b0e1944767f9915aa18b171493250e589424832927d24f26374c6c0d94cfd9d521c32717cea90e19493e7c586ee9c43127c8188e210cfd4b7e96f870ea5ef04e497b8c8a9e9739ac29287109e2b06246b64c018e16368c24d90b699f70b5c67d51358e1a3f7c89a8ddaa2b742348fa861ea11b0d7484680e12637407c0d64bed9b4e2fb26a4c2d51bf94c3e256930ea00f38cc8034b8f84860b9418650ada396321c8b68c8a9f57070c1418faaa03f1c3480f81a7034a375c24f90ad25861c2c24283930e122e3c6a49279263603d46a4915b25861c2c21d8c0109c63e6c852815aa6371c3c6008fb0971f0b5c5c792791b2e4c6a6a4c2d51bfa3004387525d8e1e33c47d84fa18e1e472c88150ada03e069c0d181a51bae127c8568fa124ba35246f3833d0e36377c9778de11e2a1c2c7a5924f1c5e33f26a4d01f034a375c6a490e505aa1c3a872d31506023aa26a4c2d7203e375c24f870b1a920b5478a8fd0a4bb407c6eb849f24ba43928b2d1650e1d497616b867b0ca63c5416a8fd0a1cb407c0d28dd7093e439438885250cf619fc329925d1e2a4312872c49f21ca1c2c88e900d22ae33642428d1307261c6438492c12205455e24f90e50e16455c8518484a2af127c8ab867b226e194c3848ded1e2b123433f8de11e29455e6ef871b093e123433d867f1bc2455c3298c83206d455e24f90a70cf6344c89b90b724fa455c38c50e5a2b2439433d867f1bc2344c3298c8320321c64646871318420c6492792c122d2399c7978ebe9f4342b480f81a7034606946eb8fa120aa441c292900d201e1c44962870b218e336470693151e9d4b160d381a3034a375c82a91070a4a1c44807901f258a0b548b88dfd05a21c3c7548e6b05ee392a962c1a7034606946eb9055220e127c89c87190cf619fc9918f3b2589431e80f81a7034606946eb849f218e44e438c867b21b64c8c79d861ea18f456438882d51bfa0b4c1688cf1218e0bdc94150559c66407c0d381a51bae127c29a843b087e415438c8eef1c3e3d1419490a71c1d3d163859159093e43947a290a70cfe37848f28c83205d387e21d870b203e069c0d28dd7093e336498a8cd31f522ed47064fa1a03e069c0d28dd7093e3e8488e853d0e1610fc8ac8e1f19b2015c98a87091bce40a438d4e1f8e1645a43848e1f259249ca7d0d0ad203e069c0d28dd7093e14d47d087191bb20b54716870e9bb3379c19e871b1b4e37649108d5506063fcc7414e2d8a6a407c0d381a3034a375c16b82d51bfa0b4c6028cd919e238b47f98e130136328c08d8ff30142452c2908b85190d38b66eb901f05aa37f46788cd905ae30140d2849f1c5a2e5c754870922d21c2a716c25319dd3e867d082d51bfa43343874fa185820c0c90c833d1fe63e82856d01f034e06946eb849f0afe160438d8719215a38b482a8cbb1bce4c54866ccd919e2433282ad11d0a7a1c2c21f90cd22c60b5c9034cbb9bae1494806871125824c5489c52c199b233c49604e2d8e1e0b5489c50ad8afe1c6c80f81a70346375c24f90ad0e164474716870f19761c2482a82d51bcd415638780f50a4a4154290871299771c2c1c984849c5b407c856870b093e12141c98709203e42b4385849f1bae06940d384850726333c88e843b0b021c642bf871b0b0e) (q (ReplayFast.packedGroup 6 0x418a87dc0e1263542f62508d3e9e67389c5cb8bc31c6d36fe9588c39187636fa92ec4f324b92f1616a830c9d8f4b0445752b1a5821c2a5c0cff30b8a026a631c02b013d4b0e0c4931a97470d645d08ba305a645aa661c45119854ba672786a70615456666c8cf101414b061ac92c101b2456497492c304aa47d438c8eef1a5e11446318b81256231cc7638bc498c706246318712a5871c3496180d91e661c241ac92e9217a43ec16b9229240e45a2914d0bd21f60b5416b835925824ba406c9229243e1c347998e2f0e1212142468719228a4c74890521f86b24b0491490fb05aa0b5c9748eef0e321c34717c0d922b2433492c80311c5e487c04e52c3a5862d541ac92c122fa48a45a2907121f62eb466582d505a60b5c85492e91df203648ac8cf11a76375c1f483ef09e6281c0d4870d124e387438889b5173604cc669818903224134808830512a21c4c4eb923b253205a40b3928919b64bd46e58c931b3a26ac4a380a51eaa48b46c58dc300ae3834242848d1eae4b847a989a70e120e4c76484751caa3bc46dd8c7511621c6c81792d90156371468b8f631dde3a5c7bc891b15d6293467f929f259534ee8ac8cf121f60b5416b835925d24c5460d8d3b08ae1c24700870d005219fc7568cdca45343ec1ac92e922b2344c38c9229179a33c428082d505ae4c5460d8bb9255639225e6cd130e320d64960917d1a860b5416b8ef901b2456485e8bcd0e12026c66c8c9919462f240c48713262a40649708e570d9e3c242a89092993332645e450fb86b24ba406c92c321f64adc19e8277050e386c33d8d85061a0c0c93e8b7aa56f43ec85e8359258245f49748ef901b2456471992b71d82350c68986bf09ea1c6438287110e1a2f34018866519321c249728fa89d830d649748303254e1c3295bc35925d24adc18192a70e194ade1ac92c121f638cc95b917d25d23be406c8d130e3248a404e8ec11b0a49d4186816917913b061ac92c125d2350c7198ef92586456433d8cd70d02386c30392930c1a180438d86650df20cdc36982cf0d221a4c700902f20b21c3476081891acd43ee1ac92c321f6352419e50fba2b20d6406c92c121f64ba470d8ba90cf619fc6f085f50be2361494286650dea3c526a4d15906b2036496090fb1c66352495b4f159e2a0c0a87dcdd70a0206a43868cd3060535261ac92c122fa17c42fa8e3325d23be46a48e4f1d42199c3328f1506064a9c3864f15a2fa3be48ac85c51e2a1b4c3298bc9031240ba78acef90d221a4c78a902e9a930d6418692a70e194ade9748f03061a4a9c3864ba99c362ea43c992b6a5eb024406c835922b21c34014870908aa4bd2717d1590f2e13cc85e8fb2a51f4a4c129835d251e49d479c906ca51f4a3c961870b0bd21c4c36c86eea51f0d74947921b1b0a1c348048f3920d94a3e1ae931b04a64b0c38582d50e1e4a3c7be8e2f1bae352460d922d0e1a35e438c858108ae43ec8198e811a794a3e1ae931b03121c44129870d093e1c3c961870b242a44dc3848e8d08ae1144890928f1c02337c901867e9d1b1c3c961870b21da4592961d2c301b20d647469159035206b477c91e320ba0cd416a8333222a4acc377871b0bd2184c85f8f9924e6383c3848cd9240e11547d987970e2206243898ecd1b1a32847068bd31f5a38c43b38d4b0e3141768f192c306b2417406c8e8d035a45f477c81a922961bbc30187031c9e2e7a8a5d1e325860d6406c8e8d0352127c0d691591f16452c3758711090a37ec38d828924823364903805921d937ee961835920ba03640d4849f1bf639bc6c286f524860c0a8f1d1e3222a4b0c82e835901b206a467491f50606334c3864ce9a5860d6437580d90352127c8928f191b0a486a88ad05d22964b0c88a83591d1a03640d68f8b17021c440d482d5066a33a28a5d2c3222a0d6406c81a922b242f422b845123ea3882674c49f01b20d648ac90a7090a33a43cb870d1f66334c66c841b22964792674d315240e106c70751e3a5860d6482e80d91d1a06b48be8ef90352127c8ac92b30dde1c6c6d385e10bd242fc7cc92731c1e1c24903805908aa4b8c8f1879718421c440c487131d9a33a46c68d71194231248d98e0d17a62e7c1998fad0b0e3e74310511586b24b0c88a80d9035144568ac911509e6127c6788e8d1cf20cd416a93150666306c69d84570e12448470087191e1619fa73cc3591cf2036498d4e79a2b244542798e8d1cf234ec3848fe708ae48b46788c1b1da21c3482e835919a60c2c7a691871702127c77c917d1d024ae46a885e11f1a448470090310e3239bc2c38e1b1e1600b40e0871b059a0b3c6ce90bf1c8539e6386905d06b24b0c669830b1c9e2ed48c38b8101b206b477c8e811cf23a44384806701ea056c0bd8e869cf3461c24f9159090a306426184571aa239e463b90d29d0f3a447438bc4a30f1c3482e8cd3222a0d648c382d5061605ac06c931aa30f4b0c8ac911506b23a348c3871301b2419288ac70d20ba0d64388911523e2334c79b82d51d793cde386905d0e22445466991f1093e456467883591d1a3cdc8188f190cfe31cc3328d511c9a38cc7c586d90dea1bc43898eab245e3d3474a92ae9c9b1c341ac8e8d05aa1bbc7a692851b4e178475586fb1ae239346b487089c9b1c348ac8cf11d1a019c72680f502b648bc7664eab86b2) (ReplayFast.packedGroup 6 0x463a6f4cde91e1e1c6a7c8cf910dd20b5c61492b106b24c6c77c8e190352342c34586870d121b2436386b90d861c3c3868f19216e1a046db920d19b23f547678c7d198e45243068f1c9a171c341ac8f9105ae4c6c77c8e1903522e7c72786e918521c4495892a70606342c38786990d2e41b49018bc923ea458c639867f0e32478c97a8ddd21424ae46978f89182e4442836cff31ace47d430f4d0b9f220b5c1ac92b1254e0c0c7f9931b1df238640d48b9f1c9e30a46858699099e131c91b8ecf09ae331a685d2b1216e3e441ac931b05ae3be470c8d0b254e0c0c6d191f520da19fc6358f271f5241aa685c2d706b24a9c18191f51bc13e4661487111ace4ac437786d51f221c3c83787090e1a4a9c6858d511bc2160438c802d19f5342e3878d0b1fe63aa47464d0b8e1e121468590eda1da3ec2685d0cd1ec633ac38c4f91a5623e4485b870c9f230b547c88e7702b64ac402f91370e113e461ac8d411ace0b5437792b10db21c4c09f81411f223fcc18192a70e193e466b386ef06b2350498d8ef91c3206a416a8b9f0daa38cc9588f910e12342c6f8871b0e1a4a9c5da8f5d059a0b3c6458be5005236727c8d2e51f22458c3864d0b9a160d6498d8ef91a8238640d482d5173e393c6149041256234bc38c91630e19342e265805f1b4535061ac931b1df2359c37786d70daa30a438892b11a821c3c3538d0b203a1c346898d431e5e1c6438490df1d1613ec12a8d4e9d171b4c8208653191940762428df11f521c6c384870d1a261c6402f90049a1742dc3864e6d9f521c226a0c7111ae613d438984a11a82471c2718cd919fa36ac7f986ad1cd9350638884f51df230546a08d509853359c92782d70dd230a494f908f1a161a2c34c869706b232449619099173e40743894d0ba53e423c6b3924f0dd20b5c958870f1a163be41ac818925663a2c5cf815f1cee42dc3864e8b8e261a1c34490871fd211d47454d0b86b24c6a614cd67249e0b5c9588c291a161c32927c359249d30a616b86e90d161a6434b8359222e4b0c98d82e70e263be480ed01d18514b465e68c3925a1412e16b84c7241a3e6c76f4e199bae4a7c70c52b98946129495c52b186b249ea7dcc35924f52fe62fc85fb0e122fbc7e092391e822fe4819860d1f71411682292b0a5834b048254cfd99fa4ac28b2d1652561399e73392b0a0af415c9584e09a58238228cbd2c1232d3cbe79792b0a17f0e4c9584f7387264ac277acef525614b9697292b09e5b3cb495851ada58246b2734d2c11cd1498e93192b0a42b4854958509fa13e4ac28ecd1d9256139ee73d92b0a61b4c3495850d5a1aa4ac2997d32f2561304660892b0992f4b0464b51efa58247ba763cec71ee54c8696093209ecf3b1c7b392b0a0f341e49584d19a58234626abcd5725614cb6960932ca37f46fc9584bbd9d8e2ef2956cec7255934567638d149a2f3b1c68b510fa21e4ac274fce9f25613dfe7638f7e96f32de49585005a00a4ac2787d2c11e1d31e663c92b09adf35bc9584bc197824ac26a2d2c11a89382e70592b0a41f4b049075245a48a4ac291ed23d2561324664892b09bbf377c9584ceb99d64ac292dd25b256141a69609068a3c34784958519ba582466a8e0d1c1256141be83792b09b37366c9584db3a58236ca88dd2c1223534269608d08a56732449585195a32a4ac28c2d2c12309331e9608cc6a31346249585089a1124ac27ddd2c11f75420e84192b0a21b44349585119a2324ac285bd0b7256144a69609128a2574b0489550bba1764ac289bd137256144562f492b0a0ff4b0483f5087a10e4ac2722ce452561416e960905aa10b42149584f25a5823c92776cec71dd93bee77d92b09d533aa49584efd9dfa4ac282ecc91256138469608e109bff37fc9584def9bde4ac2701d2c11c0537de9608df69bf337e49584df59bea4ac26f8cdf12561371e9608dc69b334b046cc4db19b624ac26d5cdab2561478e1c692b09fcb4b047f24d819b024ac27e6d2c11f99480e21c92b09d030e6c9584d5d9aba4ac278ac5e325612ea62ed92b09a93179c9584d678bd24ac27d4c39325613b0620c92b09c370f0c95852b7879e4ac25e4c433256132663ca92b0979b10dc958529f88764ac274bc41525613d8e20892b0a5b310d49584c758f1a4ac272ac3bb25613b261dc92b0a5c30f249584e0d87e64ac297ac40725614a6620692b09737102c9584e1d880a4ac269dc3fb256145f61fa92b09c7b4b0471e4fbda5823ef298ed2c11f753ee69608fb8a28b0fc49584e2f9aae4ac290fd2b107860ed496891d8a41b48343874f5b857a3d6a8e4d2b101c647228b4d00919f5388e014900919f5449e960912699f747d466e4c019bfe4ac288bd117256142f67cd90bca2ab4ac4667839b22a934a66948cdb1dd149c695892c10e1a375c21a92710e1e0d6424d853d1cc64c6c0468c00a4e30d64958870d1bae407c6788435093649c477c931b012e02640428cfb1c463f7c1818c4d22d2337489b8708a2d34ac424d8cf11bae19ec85b86c31f61388e24d92a699f733ec98a8c4d05ea388a81ec6c706053ca67948336a2df1c3c73b833f22de3e6c0be8fda980f303c603903ca0c74b048315207a562094c90a52299fe60b5c72786b706114c7e1ad80e126353d761a18f5d263d3c8695892c10bce15fc79050638afe))) (q (q (ReplayFast.packedGroup 6 0x1c6401592a719f53ab68908e011d5a1c640dc802b041a09447025271861e0cea844c71b1a9242225bbc1c516ed4826242922d1b3a361490450bf835242fc0718d67263941fe7d4907ea53f4a7c24d93250e1e407c93891370e123a4c3888dd7245a31343868d791b0a00a438c9021187d375e992870f1bae126c5ff8e6306b24c6c06b80df24e21214740871b059e123489b87091cf60b5c193931522e2481476092250e264af488e8d470256049c7778eb49cf749c424d84851d021c6c1678e7b1d261c44992870f226e1c245ff8e6306b237c46f3900d1f1e31ec3898ddf05da0bac71b8c8b193a051c6978da90e322e448aa4ddf89362ffc731903f0e1931ee24d852117fd3a4e24d852517fd4af638982d122e24af4912527189362ffc93885250e2149c6992870f24e2407c91684550e121c340148ce1093631346bc871908ae11447498ca91aa2380463d527189362ffc7319271264a1c3c6eb83591be2377c38d8d971d7e3f448b88cd925c21c247988da50e223e3c765911d234a027a6d2c49b0a4a2ffa7c7c0731f1d3cc68068f309b2f126c5ff8d970a421c4a7c7cf8f1c6e09341418da49b2f377c38d849b17fe0d646f88d971aca439c29292a4a1cf3e3c29287109acb0a0c6b252a5a64a1c3c6eb8df124e2126c5ff8e631bbe1c6c9878d97254a0c5c87383591b52451c19b82d11e961c328a3d271264a1c3c65891470e121c6471b8c6384aa318a952d0e70e220d6419f92a505ae0b4c6588e25190e1c2417b8e510e19365e6f8900d04e64a92941c2d105a64a0a6f8d3250e1e37c46cb868b17da1c6416b835922721c325f6d3250e1e37c46cb868b05ae126c5f687090e1a00a48f991bf1bda0d6479d8f38a3e70d5c991900923e537c6992870f0936407c38692a71899365e992870f1bae126c5f692711b2e1c2480f8fd11be23ec46028485091a1c6c66c92b71d823d8c377835917fe38cc8d08e630e264c6c98f8b8d244a037c87e81270256160438c8eb5262e0aec95e4beda26e1c3a992c49b06b24c946c2867b20121c32992d32517da4a7c5ff8c9f1cfe0b541818bc51c9e39c436685bf0e3219ec3089317214a1c248938d3e9ce34a7c73885810e324c5c3848fa9235a1894788929118324aa2738d29f17fe39c4310532597da4a7c5ff8ff304aa47d438c93250c41327e94f8bff05aa327c6d38d671ab614843894c9f993e2fb494f8bff05aa42b4185830d20fa433a856c2e70a4a1c4264fd2a70e1934965cc8dd097db126c94f8bff1cc64c7a984d309013937b667d92a70e19340e7d4870900be03d480252458d461a94922523785ae492c788871b1d024c725edc7131a762f6a74dce9b246e340c26784c709aa4c7c7d487091bda094c0708ef9234a3b3e727809b014a05a43ad8ece9d37340c1ac84d5090a127c24d8d86a46f340c1ac84d5246e121424f849b1b0d48de1ac8d0305ae48dc3458e9aa46f0d6468182d7246e08ec1868bed093e126c6c34beda54e1c3291bce810e360d6468182d7246e495426b8bed1be60b341678fa90e12333c6928c9f0e3242b42c0867aa15b127c24d8d86993f1c6c64f824f041a06e41868bd1056a42b2681c359246e135c6818fe51ace0b5c2638da71be638cc62186010b021c646138e7d1c7a3ea438492f10e1a4a9c67d4c279df23c0c6d68f1d22e5310e91b84d71a063f942678f0f0e36359c1ac8ecb059a0b3c6d38df31c6638f47d487091886131c26a82d7184e320c23f8e7d1fd61c340be80f500be056a641c2d7091a19ec33f8de1190631ac9428d2520323c6c6468713193a37a464582eb0df64532613c2d70c423fcc3639275061219ec7818e7c9a0748dc1ac84d505ae340c6d392991ace37cc7198485090e1c3424e8c271cfa2ff48ba90bb1e26304c3108f031fe64a72609cc13185d3c4e3418f131a4942ee16b84d7246e0d646818d671b4e37cc787871b2532135476584850e1a39f48ba82cd1c6642ec6c282c121e21c6464e8f9f22523c0c6c94f9f9f3e31bc81950bb85ae131c26b9237099e0d646818d671b4e37cc787871b2532135476584850e1a39f48ba8ef924f6127c1668e33188642ec3108d751dae2fbc63791350d7236f47678189208944d6181830b012a44d285dc2d70d8e46628bace330c02402478191f50619340e91b8d030d260d6416b91750e32458c3864bd18e3609cc5e84d0385ae135c91b8d031e1e1c6c1ac8de721761b1c7f98bdf0606449c8f782cf24b547be85287091d0a1c4c8f790090e1942ee91b8359224e187c85d870920fa47d438c931705821c3285dc61f05ae3a0c8fa87191dee1c32742c3171d0a322a681d237224e1c2426b8359099e131c16b868b0d321ba46818713217648f477c818b248e393c88b523da46e0d6434582d7247a342c38650bb8e263c3c38d82d7031204dc85d8bdf1fe6456a85dc713214a3eac0ad90bb01fe03cc7f74d03a46e1ba434c868b06b2135c26a82d7230a340c388917d185241647f98f871891340e91b869909ae46148be86e91a0614a435990a09a0748dc681868b06b20b5c66381931a161c32663d2371a061a6426b9185099e1a2c1ac84c709aa0b5c6639229189e3b3c6de85091c31331e66391e118a636f43868d0b835e334c181919922b543166a490c4a48f491c7674e19a31e06ba614d1ab0a12) (ReplayFast.packedGroup 6 0x4c2e985870e9bbb064c77c929f1bc6127c1a8870d245a115460a870900523774802928b05aa017c7c8815b1cde4504973871b0b0e1c646f38dd1171206e48ae830f06222e646c88c8a9bbb1154384929f1bc6064c77c8c150942127c1a886930d1639bc8a0871b0af216149258ddd0d4e2de47ed8e0d1b7a0f748c150058e1e40147fb8710a00b1c341a8870f09423f3c80282532429401638784a11f9e3a7c80287190b7e1c3c2508fcf1caa4a7c22b86590b021b4c65f867b0d56038c70e849f236e44cc0d550059caa336438684550e12115c9169155200a127c92950059a8a192c3558cd71f261b4c38d80e3200a47426a2cd7d09114b4e6b392d2a3b33a04831509d991235c484e4c7598ea47646a24c3ba53e415261bcfa91a1143165e690c49e5b35249324d039d02340c38d5299a5323c447f54efb9c5e3bec796861e9a8b3a046a24ca3990e32847d48d089fef3fdc8ed51418cfe1a0c6c292809fef1154384870d0052115c2288ff70e320b049408cfb1c0219fa7fbce0125cd476e386835108aa1c24014922d05ce49bc38c858123b63f7c61f8d8519523fdc34151db86a21c34173926f0e32114424f8d2e997b4a7c8474e0b84e6382c65e4de985ae1a2c6f44e1199e22f348c2501fa03e384407191db22821c6c6518c33186e30ec72f80e117524c8487d8cd9256a1c2467687189cbf407c70880e323b630cc61b8c3b19e24c8295acc3318762ea495a5005986630dc61d93211b8e33648024e35805a1c32708d1db203e2ea487d87091a763844651870d005238d472f8f8f19b22edc1268c869f1f30dc80f8c3323b630ec9908ca31a762ea4708870d21f61c240148e3522821c6c7c782431c6e36c287dd2e121f54916922931c9c2333c45e68fe4a03f1c4c80f835917b5407e1ac8713203e41940718e11175230cc61d8d71225e038c8ed8ba9224e1c246198c3b0e3200ac8b4870c9c231c4c0c4931ea10344dc38451db8e1e0d6416a91db0e2634ec3708e9721023be47084e979d2e4bca708c70f23b61c4c1ac931b01c63844384805f0e1e476c38983592636038c708870905aa440c38651db8e1e0b541ac91db25863b8438480e319b23ea47328c5926393996387835905aa399477092c301c640526c7c2cd062e0cea6c0c5bf0b02189a979c70f1a7e39dc66c873b1cda3f3274bc70f1a7e39dc916901501c63a5c97952c78a524b1a938c2cd24e1384669d8ba91c21405666c873b202943ee7d490faa28345043878e81186e30ec6c082d51b1e1c4c87d8df117fd363e1ac8d8f1a5240328a0c35922823a046198c37187635bc64b871317b6127c2424d6fa2823a046b7849f090935be6b783592282363c61b8c3b1b0230cc7908bdb23921c4c77c8d711a761b848c58c791f961aec35e8f090ada189a6b7c3591d0230dc61d8d81194630cc6b78bdb0e2635c464b90fb01c6472492191589adf4504740849f090933b67c78c6297b74a7c0c481ae9e434a7c1ac8c33186e30ec0c98c552392325c389514186b23a046c791410e1e3c848a0870f1d0230dc61d8d811a52426438990fb097e2f6a8a0ce81186e30ec6c091411a521c4c87d8df119d9450661b8c3b1866325c389813719da38226c7cc37187636047408d8f21f61c4c1ad8e0901c64b0a87dcd3b1f99363e1ad8d8f0e26062487d4d8fa53e0d6c7408c33186e30ec69d8c971b0e42643708d8f0e1e42048a04d8f986e30ec6198c9701c631d46518cd91b1e35bc3864e398d161bba63acd3b18e945668ac81691c71403661b8c3b1b0230cc2bf9108a3b71c3c16a91daa1973cac04590ca9be330cc61b8c3b1f3604dc3898c9717b60d6484c4c759d0230dc61d8d811866325c63a8fcc9d6b16046005169a2d24422899c47522654b6607192d9035149262509249245544ce77c86df0a3935ee94f81ae98b74adc62d8d7b226636aa6a3c2d506154af616b8ecb232a3eea995d2e126553b3e4cd8e9b1331377677c818b1bba36b4825870ea11b127c89b528b84a64a2a8e3c4a308a2471a945c35d05aa1c3494580e1211a49ec77c9137244a1c2438c90571a9e017c01482c1090a13cc18684c31d9d48962c0867b1b0a1964758528ba5161c4290fcd850cf538fe71986d906793fa678892991fd13b162be864d0cf54a2e1ae80e1211a1c3494f8d87093e094c89b90b70e12017c014928b209305748244cc9a0123322922cc591c7949ae352926b2489492674d84e296ff127c24d81a897132e245bf8dd09feb3e3c12980e11c4d422e84581090e213da67b48ff52492290a77ecefd1c79397627a8e5c983b336402f90159cda38f27fbc6671aa1450624f8ced090947768ee9140992f3a0464b50759df2062483a8d709a6b31a4740849f1df206840c48e070e2234d404e8d4f01361c2466c8ff7202a308460e8c231fb23f0403b854d07c20f6c7628f2a9a6b1c4427d8d349903192c329849f191a1c6c7408d490afe32047374dc99d023c9c73751bd8e1e13d48de4bb19762026a7b6cdc51eda27647c08dc91345373e48989111b9e38fa81ecff3207936666b3920f1b322f3469d921ea40b3be438251719c663be48c84e7b9df23c7463c4d2981c64b0a782cf050e1d37266e48d289ceb00a473a4e6389564c825ffccd91a7d408602f80f505aa056a6ebc70f08aa4b847d84e938b02)) (q (ReplayFast.packedGroup 6 0x4124862871b171238cc803871317ce46448a08708a00f38cc65f932506b206b477c81a90ca61aec3679065200e3a9482092f9231d41263868cbf264a0d6474d81a9093e0b5467e8d41209209546898718a09306b40d48ea920921c447038ddd0e25381e8248711035a06a424f8e07172244dc3844b9189ea3a6c6a79021238e2e440be8de71901377627a8e9b2492115422884571bba1c2479a90df202e3542824c1ad0352127c89b8709204200a48244cbf99fa2bac38789991996254494f8a0706b232fc36786c90da2140427a870d124e21f438889b5222641948268d0f0e26275c91d8d172232336c6e592891236323c7638f55135624bc9568dc51b16413c7748f791ea645ec7798ef11482485c7ac8f69223e29c46568f85195e29b46998d731a0a42a496992bf16aa3b540c8818f205e0bfc1808b291b02408c65a8f51196e43cc7ba8a7919ae15fc81d849f240d43ce84b90f31761481e9038ddaa05f40bc6c0c71b1d0233f46a4929f1daa3be46b98cbf0e1e0d6427a871120ca1c4c38686d10d9e1afc66b857f1b02127c85991ed1f2e474c6d9847d0a963722817ced519fa32fc94f870f06b213d438890650e261b246b992d316aa281c4eb850112a221f466d89270e1a413488c8ec71b8a3de44da89992226343c68b891b125e413c8bd921724764a244d58d8b1ea63bc488f8ccb1b963d547b48f85191e4ab47748ef31eb232b465792bf215234145388a6d1a66290436886cf0d7e2bac8178e570e1200a461f8ca92192388c5948683204632d43338f511aa232dc7ba8a791a923a047eb8d810c4e428c6d94e57a53e3b5477c8d73197e1c3c1ac84f50e224194389901f0d921b3c35f92e108aa395c99591d31f86380437f91ad0d053f0e7d48fc3090e15442869092a05f3be41ac849f1bce38cc38286650cce40bc5ee92911d261c2276accfd197e4a7c387835909ea1c4483287130d9235cc9698b55140e275c280895110fa336c493870d209a44647638dc51ef226d44cc91131a1e345c48d892f209e45ec90b923b251226ac6c58f531de2447c6658dcb1eaa3da47c28c8f255a3ba47798f59195a32bc95f90a91a0a29c45368d3314821b3c5759037035604cc0988b2919ae408c38d8a79196a3d4465b8f7514c6298484b90c903d607cc76a92831c520bf4799809d0e12044c6ea932a9c531c3c7148dd3207e470408a810f059e36ba941c2f9250535ce65f929f0e1e13d48478710997f1c3c94f8359197e1c4c7038b7f035a3be46b98e5d1f262ee460d8fb11c9234bc803857f0e321c6c95583011bcd3e4e3878e5d1bae1c2494f8359197e1c4c0d68ef920ca1c446f18e0719b233c472a92b71f2648cc8d287191702457c36986572379397694f870f06b232fc38981ad1df2378c5bf90651c0e1a443498e5d1caa13442628d711faa1bfc78d848c9cbb1c3c3498691253e0d6465f8713035a3be483287111bc62dfc7038e5d1d7e36fc25192331a86323272ed0411a5e392438c91f5255532fe65f870f1cba2ee48e98d9f186230cc3498f491f621c249168e0125ce1c649559253093e19fa6cfce5d0e1e474c5dc929f1b3e3ec4985913d1f9e4014388901f20ca35c4700926b239d367e72e870f23a62ee465f86c31b3e1c449158e011855367e3618e5d0e1e474c5dc8cbf1b3e12ac6808e0118571a0c9738c2a9b3f407c35c8e5d0e1e474c5dc8cbf1b3e40dc65e8e491a5e35c47008719239e4aac68051cf8dfe141c84e4d9f9df2064c6b88d9e9cbb1c3c65f8ea90e19485664c90f4997f32fc32c82550e3132fe8fa870d19fa3fcc3878cbf1caa33bc3878c991b0132fe38791d3197e1a447008682997f3fcc3698cbf1772474c7008682997f1c3467e870f1fe6395465f8c991b01368e949867c99fb33f43878da30e1a4a7c82a849f04a6489482b84849b4733f4387929f20aa127c9168da300be1c2422d8453252639228a0c70f05aa3b7c6884d9f9c021bfa67eccfd0d864a4c6cf849f0cf5367e1ab929f01c206a2903c165013933f61ab929f2516038467e84f50e221c3483292070e26474c6cf8fb308ae380494991409b3f4a2c67e85010e1a481c94f835701c213d438890650e26474c80f86cf0d7e367c25d84ab242a06ac72e91cf1dba380433286671f8639d4384855124c614348494e7584a61c341ab8e750052389c1388c3f02ca0c546ed82ff05820d0438c82cd20693b7694f835720ca1c4c382850d090e415c9498edc99fb0384945835704a633f45dc8c1b25262dfc7244d9f81c24a2c6cf825319fa4b7c5dc8c1b245a1c3488a8c4d1ffa40248195115a22a38e49498e209b3f13d43888d9f01c2493a90ac0e106b64a7c83292150e252f7624f86530cf5485624f870f04a6485494991d31c92194c33d4e079c0e4c6a5c8c5c50da54a467d4929097cf3ea46a24d819caa4adc90390cd1ae2360438c4dc98e1a127c6e48e01093a126434192e70b0e4a4c8fa857f0af21c6438d80311af24c5c87b8ddb1c0a1c245f38b9117ba477497091ad19162fbc7e08ca917f6323484587231f8e2f242af86251c7a491478a9145191137266c29009206547b6386848723da114422b8e0120124502668ccf1241d4bbe2e285bf0e321c34018857f1a924bbc668861b21494bbe740906901c64ac46f092ef1b912e261ac82d51bcd) (ReplayFast.packedGroup 6 0x30a6387813f194a0b541ac8da71ace35248bc8dc11be61c6c166817d1cfa344c79187189a074a9c911870f05aa0d6465f80e30e263c3c38d8d031b4e359c78a8c051e2238bc6f982cd18523a5c71e8f9b17ba4a6438c847f1ddd30a6614908697bb1c6c3898ca505aa0d647cd8e731df246ac2948e7d17ba429c38892910b0e4bdc38481b917a139ce38990871b594a9e911870f19fa0d6465f80e3254e1afc36486d11ce61c4c8228fe50c4a17d489591a30e121bbc8a08f251f3630a438291498cce4522822c2d506b23c546028f11208939ce95386d10d7e488c38782d519fa0d6465f80e31ce6369c6b38d49180a3c448bc8dc11be61c6c87582cd059e380464e8f230e323ad46898e7d02fa45043848fa921293c8e645870f05aa0d647918f4102822eac6434f418e1e0b547958d3e9ce733f465f80e320fa1c64911870f254e1b24368862524ca1c6c8d186ef1e4a0d6430f8ea50b0a161c73986bf1e824bc47d24f418d021bec700866d0bf61c643848fa90e1a3d045fc82c11f6e477401982551c09468e67e85f5197e038c83e87190dea1a0424f912b23454a9e911870f05aa33f41ac8cbf01c64a9c788930f0e194a9e9538d029d4b39f433b8ea49a0733f465f80e320fa1c64911870f1f76340c38652ef99fa32fc071907d0e321c3c16a83591fe61b1c97790850dde1c6c3898b8917560c5c18c90d11e4643746554c07835e2f6c77c8c0718b9437624f90dd1af132ae38c8f230d0219ec7008587193a32ac64552a7a4461c3c6b383591b4e37cc78a8c0505aa411418c8cbf254e3b845ed849f219619ec804870ca08b1c4c8228ef91cfa350c80c52a786b2488c38782d5180a3c545d487110d4e43ac3338e01254e3be48498c1f1e3a302c7eb4f1d997e06846a4871b06b21c3c6d38d6722f20b341678c9d19161a9c6f98f1505aa3c740be90751a7e455c0449260a54f352438d929f06b2488c38782d5035e39f48c78d130cf61c3461187190b0e47d493c8d03254e4b527ebc7131afa4a647eb5223997e038c1ac92231856369c6b38f15265e4cac3848bb91e0611443868e0100523e943414f03997e038c1ac92231e0630ac6d38d671e2a4cbc9958709177237f47d88d011e221ae473d84ab095e1c4c7008de921d539ee67e8cbf01c63ad46ff871900563e92995cbb91e1e1c6c6eb8fa92656115416b924b090a38f419e8e7d181e0d246b88e7aa65f3c0c9118cbf01c633f4787871b06b21b2428084f50e221c3499785870af216142c091f520121c64955931700623ecc3848e051f52477471e92d51d4e2fbc6078c2523260e0c8008cf9265a12646fc532f8d06188437a932e98573c0c67e8cbf01c6449c30f907d0e121c6438680311f49488e16a8f0319fa0d6465f80e324461afc26584f50e221c349878c051e2230ac875530fa63a41f4681871898573c4499785810cee1c646818484a65f188433d86fb093e2f6c99752239d3633f465f80e31e061b4c9118c2b0df247d43104c2ba44647d434152239d363c0c3698e4f05aa0d64186922309c6114422b8c2aa4473a6c67e8f030da61a94727922305aa32fc0718d5d1e1e1c6c1ac930f177e369c6b38f151c5e37cc6448e63059e303c3898e3d19c63ea460e8be11d0a1c225dfccfd197e038c30f90090e193c0e65f80e319fa3c3c38d8ff30da21b1c2e285bf0b721c6478191271fca4c743848ccf037200ac5df90a517563e9c8d28c631706138c60791091b4247425dfc6c70da23fcc60d8bb91f6230ae7008c2a9e0716fc38c86c70da2184438682c11e06306c5dc8e010d053c0e30885ff1ace369c7f9835905aa37cc788830d1e0639f433d4cab8e320aec0db8cab177e34da602cda719fa359c5d48f151a921c6c6029269253e0d3c65f80e305aa45e46ad8b8924e24bf416792e70e320b541a78fc5171e0b0438652e78e263a6c2c08d1325ce188424f8e7d25b63be438884f50942316c60a84e29f8b3cac16a834f04aa2eac6438fc5061a0b8c1a28c8b1cfa45b48404fc585821c32934c34f197e038c67e870f05aa45e46ad8b8924e24bf4167871324d232246508fc504aa3cac5c990fe9f8b328438c85810cb21884628870d1f8a3e8438452698e1e0b541a78cbf01c630e464d917d186e3a5c3848f9b24d23be473e8d130e321c3c16a834f197e038c60e8fab1726321c8858b8e980b352438d8ba91ace369c1a785bf23a21c6464d8c050e1e0b545d592fd190e42c45c74c059752474464d85bf0e3218442d986cd0d8e1b446a4871b1ace369c1a78cbf01c636ac60282d51ab62eac97e8713194619ec384849f25d930166028fcf1fee4ca27d2c70d201233ea792ccbf01c633f4792907d0e313c96792849f05aa0d3c65f80e319fa3e945c491d90e353e9638682c11af60d1412a830c9e4b1c347928fa4a0931c6c97792649f4b0b5465f80e3216e42946da4f259a261c6438682d5197e038c89387091a063c9266ec2fb05fa33728d2cccf0e1248b48d28fa4997f32fc3869049264a1c2416a9278a64b4c947d492b10d02410c242531b86b24c6a992ccbf264a1b0c67e83590352194c24f81ad05aa361438686590c96350438c90c526263e5493e825500ca1c241868b7b17ce1c4c18c8de70e36320469a8e6ea18b1b0c65f932519fa0d640d481ad1a82192c77c8653093e)))) (q (q (ReplayFast.packedGroup 6 0x41c40c98ebb206e34827c1d29f14da29e47c1871b06b2038483287131eee36e48ea8ba11fea1c247a18be7093e41525d0ca790e362e845d34ba394f21c6c1ac8b450e1a49640188ba305ce2dec8388ba7974e425c76c51cd8e220b9c0c98359239a351a811d22315d61c44969835916aa26d43868951124e413491d928910fa444c6878d17123624bc4a48dc3135a362c80f8b451652408c8548def0e26275c88c8cdb1ea6323c76389431de24ab46e292971dd23de4779911f134a3e046e6917b242e29c47a782d5175a1c3c7b38f5920e232d4656819305ce3fdc6868caf24de3abc536871914963b946998cb71a6236e48d88dab1f6612ac2548e131d6a34bc24f91c89e9f488c4eb87132232249c3868711209a254443e8cdb1d8e37147bc89b52226343c68b891b125e250c94b8c8f255a3ba477989a51f0237348bd8a41242e48ec94489491b8626b46c58f531de2447c68d8f6f1eaa3da48548aeb06b22d5480f8b4522c61c645258f4f06063e1c5ef8cd320e23d9c95091ff133632b48d88eed192241fc9868df69e9f488c1ac870d22c61c642c087111e9e275c4da8951124e413443e91131a1e345c48d892f0e26336c4a192972232323c9568ee91de626947c08dcd22f63b1c6e28f7924764a244a48dc3135a346c6c58f6f1eaa3d4c7788f6921522bac5aa901f168a3fcc1268ebd1b0a334c3418f611e2a352464c8f3f1a9a326c37e928e9ec30d64648861e9d7b488c1ac870d22c61c642c08a4b13ae1c4c88c89270e2241344a8887d19b63b1c6e28f79136a444c6878d17123624bc4a19297191e4ab47748ef3134a3e046e6917b1482485c91d92891292370c4d68d8b1ea63bc488f8d1b1ede3d547b490a915d62d5480f8b451d7a0c2c83882eb1ece4a848ff899b195a46c4776907f0c3e038c93d8cc31a5d41fe5758da71e2a352464c833720fe1c6c7b082cf260137be38892d306b2407c386818917b637bc66990111b36458c1818719223a093467e8da7193637046434d9ba53e488c386871125a60d645ed8cd3202206246f78e7d20ca42a45758b5512a2249c826923b251221f48898d0f1a2e246c49789491b8626b468d89b51b163dbc7aa82d5175a0b4c168870f134e366c89b8dbb191e1c247b592ad177a3a4c7788d271eda31cc33f8de11ed2268c7bc8e810cca35447c08f7b22f6394417b911d01063b048964e518e1a40445a28ebb1ca24a3e83892cb190d4b4e386835925a606249478d670dde2f6c73e8def19a6447418182d50e1e449489b8e230e114b4e9698712a51f03849474e599cb2187c3118c3d0be237da88dd11b193234225bcc7130a522de2911d29f140d3a5e3878f9b241a3a5c9169222a58f407c2f886e1258e1c428e8cdff23a216e45d49108a14b300c19f51978e1e3ea48cb91c108aa488e285848699fb384c75a52879932189a608cc3918214c5e98b9286997f32fc0718cfd24461b3436786c3214a0b543878dd70e1a1c240148fb11caa3e9467750a5a4461b3c36190a50e12375c38692e1214a1c247d492230d761b3c94f8359197e038c329927d224e115471e8f151e223014822908d180d49f61ac92231b0a196438c8255061a49f432992e1214a1c247d48cbf01c64c747878da71ace1c6c8bc915d21ee0b345f190dd1e8e322c9048b951ced4b8685287091f5233f465f80e324461b346ae835919b2420c9708da71ace3c445cd870f1a060cf2852d2230d9a33f465f80e3214a1c3c7d88e551e4633ba7d8d2230d9e1b0c6c28fb118362ee4386922d00523f7c24f8cfb1c913e3678a8f8ca14b017c67e835924463614852830d24ca1c6c3668cbf01c61c3407a802902b62ddc6ce8b9517ca3374645861f059a38ba852d2230cb2095438c5265997e038c67e8d4924461b349325227a44e321a911d22319b2429416a907d243a3ea438491030e19487683e921d244633f41ac8cbf01c63ef48348e730e12420c6ae8dc718be1c4c9778ea5252139ce9118cd9214a0b5483e91030e1941f667e8cbf01c6487483e871924464adc9708e550e1244240158fa4a14b48749118cfd197e038c38792b725c2395438490591ae216fc311871900563e9290ed22319fa32fc0718ba9243a1c3c9708dab1caa1c242d98cef1e4733f465f80e31d6a1c640158fa4a43b488c7608b9b1752359c6d38cd906b20b546f98f111a0613346d58e9b0b664872681cd3f1b6a3e6c91684851cfa3be40be8daca447488c38782d51a0648b46da8f23197e038c8524f23a4461c3c16a8d03245a39dc9068f2306b20b546d3870d1a921c6c6b39179059e0b347888c051e2a48b43898e731df246ac2948e7d19a61c4468986811cd61c6482193049e47352438d83590e1e359c6d39179059e0b346f982d5027e37040be8f231cfa358a681d2230e1e0b541ac8d03254e45046d38d671a9245e46e0871b059a1c3438782d51cee0d6492f8f471e820ba4121830ca283488c95391410e123ea465f80e326394a9e68192a724461c3c67e8cbf01c630a48248cbf01c633f491192a71a0630a43878ca5062e2e2434386ef2346448c804870c994b33f465f80e324464a9c6818c2920fa1c64387813f194a0b541ac8c8b056a2f7492b91a399fa32fc071907d0e32488c38786870dde4c748d191231f5218943848ff3262d2f76387813f1e45) (q (ReplayFast.packedGroup 6 0x4a7c1ac8f3f0352038c7648e5519fa1c648b182d71a9d3b261ac870f05aa3bdc93c87190e123b2467e4de3a53e0d646f18bcd22ce3fcc12a824d0486026438c81a920ca443c2c0849f0e2237fc30f8c9b1b4e34bc64384b51b820b5c16a9188a2cf4a7c6f18bcd197e0d648b3871b263e361469e830305a60b54168870f183613cc1f7871117b6419417582ed093e025c98b8dff0c3e326c6d38d67190e0c6419d9137059a1c247358c2c983732fc6f191670e360d6498f8d850606306c0c4871105aa0b5c768906f1bfd306e94f82d50e1e33c416b8bcd06b206bc0d6849f011a025c60d8fcf1b064c5c6978dff0e32303c8aa8e3ca2cf378c5e68f2d07ce3c3a6ffcbcd1bfe459c5d49050a63f4c7c04b808d1bc632fc1ac93170d06199c332867b093e39f45ed871118ae0b5c16a870f1aa2497262bc7111df22f3477b83091e9a1c647278c571bfe443c9868c391bce05f469f84f31ad94c5e1ac85870b021c648b182c105ae0b5498b8e050e1e1c248ee8cf108aa3ea46eb83ed1d4d41be1ac858120dd4c7e94f8cbf06b206a4832849f0e2219ec1ac858120df1c648b182c105ae0b5498b906f0e11378e94f8cbf06b203846f190650e220d6479f849f263e3be4129921905ae0b54168870f09e633c48e38dd7262a360c768870908ae00a47008da31b0a34f45e58d9d1d421bfc8fe8d771fba30c41f18e091d5a1c6a90cc3591e7e127c90c925126453cfe94f8d8698070b5c6018de69c170a0c70552b5a56a3cfa64acd670ddd45567d491549da33b443874bc9979232527b2d2231eca3d526e5d2231b963d52649cc931a2d3d7e9118f5ea537488c94d4cfda56a33f268fc709009e347a8c2ce01230a0d64129929324ea1a0a8c2c359230a0b5c86987191a5e160424f90331b0a40f46488eb4a1a7095486952d78e1a1c2416682cf208e4b5a869c2d7197e0d6477b870ca30b0d648c28e0121a649d48fa867ea30b0d648c280e316fd46161ac8cbf05ae1c348c2830324ea402481951859c0246146d38d6724523c4c697522984aa1c62789c2d71cfa0cf42c08f12a30b32fc8c28e4f05ae0d64184922904a647d430f5113a4ea444c81951859caa30d461c91850e2632fc1ac923705ae3804902909d24364a4c6c28684a13b395461a8c39230a1c4c1ac9237213a449c384861f23ea444a84ec3591c0248147f9927521a5481694f849f1cfa315490251d1a3a219dc84e52378dd248da794cf291df5385638d827d1c294b469688e10987f32fc5a24eb98e1a32fc38480291d724a4c61f9047093e36746c2867a9be739b424352cba1524b2a6a7ccbf1a9d4a469488be6a3331c3416a92790e123ea41a991630e3216048cc830f1be63a0c89486229be7369c6b38df2a3330d4c38682d522c61c6498692790e123ea48cc90f124be2e4c688919500ca04fc3898fbb1dfa369c6b38ca125fa3efa8ccc3530e1a0b548b187190b020c2c8cc8bb505c6187c6758f471b4e4bf45f44d4f9a9e1c341ac931b01c6300416a91630e32160495a8cfd204649e43848fa91e863b2484a8d2f1c02127c3418d891b0a32a489a50239a9e4c6c07183590e1a300416a91630e324ad467e8c9b18724c342c090231a321c6c7ad8ff30486093430f8ceb190e3c445c4831916f13d6e6a7931b01c61c341ac8c0105aa458c38c8d190e364ad467e8c9b187216047ad830306122f7c6c2868320423ea48938d0919623d0c6b387131c02363c98c502185aa0d643868709005203d402f90211f56374404f8b991786489c6454c01a636035c07183591a9e408c386870f20de1c240148c0122264a0495b871924b20b048768cd91caa427c760916119de35245e08487178605bc38d8c4f189643dc0dc8be316ea38145ce8cf31ffe3fec03d82f300f233d45c1834b068e37447d3904703ee07d48dc8ff0a1db43b438752b78e1e4ad467e92b72261444e3869009262d4a0622884571c024a0433f4c018e1e3fcc8fa825518021c642528e5522263ecc90a8d2ea6370d645bf931aa42b115c94052b7a56e395490a8f3ea5031c3422892811b0a40ca98dc70d2046353c98d906f0e1200a43878ea90e32095416090cd19f6444c8b284571c0219fa8b2c70f22ca1e5c72d4ea98e1e1c342c08d2f22264adc72a8ea91ae23fcc9438d4ca6370d6438682d526363e4495891630e323bbc87c92e50e1240848b88b890e363a047938e6ea5cb0b5438692b106b2458c38c90f91a5e31a49724d4fa046094c6a7870924f641bc386922525763ac293dc35d01c249ea6a7c35d01c249ec386902304a603846a78b9719b2444c387929318e619ec74090570e36195475651138e1e128c2288fb2a0474a7c911870d20461c44664870f06b2038483289d7136a2544493871319b64134889887d2232323c9568ee91de63aec7ac8cad04a64b4c93d870d1d02121489b901b245a35443848ec500521c6492c82c12611332612983590e1a30ec75882d5093e332275dc99b25162662969d29f24461c449698b552046094c1ac92931d7626d43868951124e413491d928910fa444c6878d17123624bc4a48dc3135a362c070906513ae3d4c778871319b644647638dc51ef2447c4a19297191e4ab47748ef3134a3e046e6917b242e29c468d8f6f1eaa3da47c28caf17461c645258f829d77094c0708359168a) (ReplayFast.packedGroup 6 0x1c6438686771c0244dc22b87091eae4b5e01692d69a471c347048d229abb1c347048359197e357489c87189abb1c346f187130a5238241ac8f4d179a35742c0930d19fa1884747917d09623f248828fed1b5a308c37a8d88a3331c346f18713197e38241ac8f4d179a348c787871b23322e7c279924908aa1c2497e80292582359c8879117199e187c38c82e30b0e0b0496bc1b925ad4bf665f8e0906b24bf45cfc71103260b9c5cf8c68a5fb1c346f18713179a38246918f0f0e361dbc97e91cd23323a7c2798ebf2492115c8c251cda3321c346f18713179a32fc7048d231e1e1c6c16691cd09e6492491684550e1200a492682e305ca472c84d524d8e1a38241ac9199197e378c3898bcd1a463c3c38d82cd239a13cc92484550e1200a4916830b056e426c92691cba39634940ad5199979a32fc8cc870ea07340e43874edf9dbe39da5ecd0990a1238f2704ce0906662d545ec8331175a0b5c38689271bc61c4c88c8c9319a21c6c16689512122336c65f891b05a60b544978e9f136a413c8bd8f731d722f3457587090e1a378c4eb8ccb124e1c4c88c8c931a3a4a244d58f65128e370c4d38f711ebe3da474f89b51b764a6c3888e6b0e1e33c453c871b223e12ac6738e6319fa41c46508c3f2596321c0788d1ea23f42a457587090e1a378c4eb87131d3e26d44939119192634744a38dc3134e36ec94d8a41251226ac7b88f5f223e332c7b28f690e221c3c678909119ca3ecc8ed9071254232b47ac8ef31dd24ab474e8d07234e322c877921314953ae63868de30e263a7c3888e6b1d71337e66f87189ee70b5c16a870f0e1a378c3898f73232e11547254ce783260b9c6734cd19d020b546a4870e9c130cc46188e090e1a378c38992d919a231d438d4cd18662382438682d71bc61c4c96c8cd11b0a2f6416682d51d3e465c3888fe10e11382666882d50e1e127c6c28c3106662f641988bad05ae1c346f187131d3e1c444da91370e12382438d82cd199a3fcc04b9046999b1c346f189d712a21c4c66d89272232324c68e89471b86269c6dd929b209a246c497904f22f6332c6e58ccd1356362c7af8f69093e44dc66181330262386c61a8b550326064477b8dff0b7647747c64ef78e1a378c389871b226e1c246618d851a5e3bda704cbcd18e933462dd82d50e1e0ccc5aa8bad19962f6419882d719a21c4c4eb91191d3e324c38889b51b96382438d82cd12a2373c66d8ccd1982246c38689271356251c4978d8b1b86413c7af89a722f63da46dd929b188239f489b8cc30e123b4c160802d208d3b4e73e8d2f0e31310674f87110e1a39ac3878c350326063c0c88c4101c606848cb87091da61c640708cfc9da71c341608ed322ed310670d8c99256204cc33d913719863e348eec70920e229e438d8e1b23ba31048328aeb0b02483c85492cd0e3230fc66780f123ad4196384871b20ca34bc38c50658ac2337e1608cde9c130cc47048c99093e15fc33d4e099c3630d461880e31c1133466f1870c9a933524668529fa53e4192659d29f035d41ce94f90729efb4a7c7be4c3f987e32ca96dd29f25b5488e9118f66a52b30fc94a517ba44645ea838cc3f20e1423e94f908e9b0f4a7c6c34cada44632b278fd29f1e3d467e94f8d8698d34a7c0d74c99a53e06a27f9d29f03593bde38c8cdf849e337a75fc4a308a23afa725c0e325621212823c7111cd63674672904705d6392a6f1cde31dee0b5c6a74ef79dee094c12a87191fe616041ac824d0486326430f80e3256243e46978c69233e3bbc694871120ba44ec6f191fd1b0a4ba46a78e41231e19b46b08c211e36443264cc5811b4e3c5464c8d671b8247e495a510d8e321604886861f0c4e480c69490990be21c8c3888fd917ee2fc41ec8fa3188e43d28fecef704aa1c6424f85810cf53bde77b91fd05821c6424f8d58a3fb378c65f835906060b5c6a74ef79bc632fc1ac8ef706060b5c6a74ef79bc63bdc16b8d4e9def32fc1ac8ef723fa0c247278ec9253e30fc9118c5506b23cfc0d480e305821c6467e8c39261a41e45ed87112186160452582b7057a361448890a9035e3be45758de310fa46ec341866d224e369c6b38f11067a25445aa8703030219ec83885fb124e353c67089d9093a3b3c0148f7ea24f449c90887089d934a7c65f83590612393c5ed87111dee315479f81a901c60b0438c8cfd094a30e49868581056e36146f18ec9035e3be46a78d190d0648dc38d866b0cda1c0c86085fb0e12411c18b82cd1bce38bc34b8fe51cd2444c2318ef4a18348b41ac91272182355c1669046a1833ea48608e3c9def4a7c8fe8cbf1bc60d6462a8ec91e7e06bc77c81a901c61c3c16a8ef706060c2493c87191b0a393c384858119fa36d491686831f5242543368e531a5e0d7c6068c0906c612745e492389b6b4a7c38782d506b206a46da808919c147f694f8cbf1bc60d6476481af23fa1c3c16a8ef7060649e438c81110e1239dc85f817d1bce42228fed29f197e378c1ac81a901c63cfc8fe8cfd1caa1c628feccbf1bc60d647648f3f1caa353c38c82d706060c246c282bd1c9e4a7c1ac81a901c606bc62a8bdb0b021c442528c39186a3be41ac8d19246e1a0c38d87030cd619b42fd91fd1d663f641ec8df5233547f616b8359062e0b346f38e2f0d2e3f948fe8ef49cab458c16b8d4e9d93))) (q (q (ReplayFast.packedGroup 6 0x3a8c931907306a2038c74b8cb3186e418c77c8ca10e36300c166923f0622329c79592faa4c71a9c29492630cca47aa931d263216a38048d64ea39e9a30ec575870d1bc61c4c6a78e9b05ae49e43848fa91e3e1c4443e8c6f124e3a8c91680f701de121c2368d7d08ea329c3558c8b214a4b1c81685291c023b3c37f85f51c89429616b907306a20c3c07190a4a05b14a48164ea39f520b5c90691951d9e3a8c839835101c64af2751c7131d4614a48a44ecf8e263b3c16b8e330dd23bac19c8b5506a2369c8388fbb0a521b7c07191c521513c7e3868f1f093e0d646648f4d1a9e0b5c74d903924f21c246378de30e264a446338c65194e192c66b871b21363bac8cf80e32132423c816519f8e1a378c7a68d4f1e3e1c4c1ac82d71d3640e424f8cc924f21c249488ca7233e192c66b871b21363b2c80f9083261d3c7e1ac8cc9233e1c347a68d4f1d360b5c93c870918de3c7c96d8cb325661c4c77c8c371d2e30e461885b322a23c4482c50a9a15225449588fa92446450c353867f235b46b437f519f86b63d340708cc90e1a353c74d82d724f21c24637919f253e127c3898d4317cd3326664870d1e9a353c16b8cf10e32378c38983591d3649e43848c6f2516326424f90f917cd4a2e3868f4d1a9e0b5c67887191bc61c4c74d92790e12038c67e8c39186d31be637928b18c21c347a68de306b6353c3898d8705ae127c93c92910e1131be3868de30e1a1c4c7a68d4f1d360b5c93c87091f5231bc6358c711f72160477792b10932038c68485b10c4217cc2fb8c511dc642bc2b54fb98e1a1c4c7a68d4f1d360b5c93c87091f52318438c8cf10d0e1a3c9488fb901c634246e3906318721c6c1ac8f4d0e32127c3868d4f05ae33c46598c0324960d248e84cf186b2458a931cc6708da498a88dcfa922353d367a687131bc61c327a6ccbf1e9a33c490c870c9e9b1c3467883591e9a2f3479691391cce1c6c71792cea2730d6467891390e3133c665f82d50e1e33c416b904b232e3ecc2408d4905ae1c3465f904b05aa1c3c67891971f6612048e0870925b2127c23a8bad2232324c4938d1d19b64bfc4d58e9f0e22413448d892f129234ac6f189d7199626d46e5871b1aa2367466f8d98a32f2f348cb4d51a1f235428cbc2d7197e412c28582d50e1e12ac96c849f08da33c48cb8e3d1fca380c3848ccf1b4e38546978718a5b30b5c65f904b05aa1c3c678835925b2465c3848ce50956142c71e8fe51c06333c6d38e1525b238f423f846d1a5e1c62672c2d7197e0b541ac870d25b2465c384904b08ea1c3c6788fb319ca11f46a8907721f21c6270acf2d1c2a3c046ff504ba09612347be8c69209624ec74089512232324c4938d1d128e370c97f89ad0e1a378c4eb8d1b1eca1c6c6ce84511a5d36764a8870d1bc6275c22a8709124e115c9168cf106b244646498f2d0e32293401682c11b3a06e45e692a319362e948d38e351c163a747dd8d45066e345478a8bad05a23a7c4979321134e1c444da904f1d323dc46dd81031cd645ec67f8f5f25363c3a951c3591e5a4a8c19b833f178e45aa951c70903720b0401683591e5a0b4c1688e9f0e224a8c7358e0b24ce321a740ce8109113c3e3848719005a29345aa83591e5a337c0dc8bcd1e1e382c53c833b061e4a52634cf7d18d2412c7968bb505ae0cd4971870921aa1224661848d0e36333c22b91210e3206e47238e2119292ed67be8cf118d20d648258bb5235e2f34787871b19e24b047d48709179a3cb4887871903723ca41978f5d231e38d67d48709199e48b471a8cb8a35f3df463483592096463c22b84510e1a46bc8908718976b2ed438682c11ab21c627becf7d06b247dc7f9870f05aa414a8fbd1f71bc61c328fbcef90e1e0b541ac8f2d1efa48348fb916e9efb31a4916918e98d30d648258f2d18d24b6477c8f7d0e1e0b5473b922d1d863fa482d87090e7634fc8bf8f9b1fb53b0e3878f2d02fe060469f83430e76369c82d87089cef3df438782d506b231a477c8f2d1cee48348b7817f23ed3df68258f7d091a1c24916845120ee34bc38c4f7d9f52115424750778e1a0b0483b4fe99fd2124274fc2d705aa3a7a825c359093e412c7be80e305ae3cb46348ec305aa38cc3878e9f19e21c447c5833b1b4e3eec7f284831ff13b0e24f8c691df2412c7be80e305ae3b0c74f870d197e1c446f18193229e467c6ff8cfd0cee1c64750926e9d870b54825d04b093e0d646348ef91e5a1c346f18ec31d3e42f48bf8fdaa17b42f4872922d0e7637ca761c70d1bc6127c65f835918d23be496c8f2d22fe453c8cf87111bfe33f433b871905823b0a825c49f06b231a477c92d91e5a3bac765905b0e12412c3878cf11f763a04241871b1e0a1c445ed8fdb0952461434b869d24aa4b42825cef91d36412c7ed817f1dbd3cb665f8f2c9d2f1c343878de30e263a5c8258e6c9e5b3cb47048d2324364a4c90f4d2386b23cb424f919e9e5b0d643868cbf1c123d345e68f2d0e360b341678d231aba1c448da8c9d1cd6378c389876f1c7e40e48cc8c35187245f42558c371dfa3fac384847f01e234bc38c82c125194666704870d06b232fc7a68bcd23323cb438d82cd059e348c6ae8711236a40e46f187130ede38fc5eb8c9d1d6a37fc38c8587058245cc72791370e0e18048d68fbb0e12333c96b51378b0e) (ReplayFast.packedGroup 3 0x353c74d82d724f21c246378de30e263ea461d849f2522319c35592630a52450c8d68e48a4c70d447a68d4f24c63b2c16b8e9b0e1a378c3898e971876127c93c87092522192c66b8f1f0e221aac6328fa925c642dc24286811a2619ec2359195257a2fcc334858525262f647e680e31fb237e47c88bf517e2400a931cc3b093e1c346f187131e9a353c74d82d724f21c24948864b19ae1c6c78f87110d5631947d48c6f0ede4b8c93190b7090a1a0433d846b06a248348ca8bf30cd216148c68bd91fb236b469d8df917ea2fc41ee8d5f188e446a61dc70d1bc61c4c7a68d4f1d360b5c93c87091f523c7c3888c6f1876)) (q (ReplayFast.packedGroup 2 0xb5c65f87190b0233f472c8f111821330e6378f4d1bc61c4c6618d2f0e32353c65fc2d7197e458a637c70f18de1c3478f8f4d1a9e0b5c67887191bc61c4c90c83591d3649e438492b319fa30e461b4c6f8e1a3c7c7a68d4f05ae33c438c8de30e263a6c93c870918de127c87c8be69e3f3c7c388870d1e9a) (ReplayFast.packedGroup 1 0x1c341ac8cc3256203847a68de318dd3d367a68d4e98df31bc661849f0e2635ec77c92b101c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x18002100200000000100021000000000022010000000000021100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18002100200000000100021000000000022010000000000021100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x18002100200000000100021000000000022010000000000021100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 65, 112, 121, 125, 168, 173, 188, 225, 236, 241, 255, 256] 0x18002100200000000100021000000000022010000000000021100100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
