import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x620b414825)) (.fork (leaf 0x13a23445885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xfa5ed25c)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd3da0246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12964b494)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbad6e238)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x134838)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe6dc6250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23b4688cd)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x105e04406)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xdcdb224a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x133e604be)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc758730c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1388c0)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14c868)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1a224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xff5f725e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd85a9350)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13d84a)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xc0d7a2f2)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xecdd2254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1546a128e)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb55632c4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10a60d418)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe0dba372)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13be704de)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xce595242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a8c4)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf5de43c6)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1736df2a0)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc21742884d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfc5f13e0)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd5da4346)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c651278)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbdd742e6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1358ba)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe95cb252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1468dc)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb2d5e2ba)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x108609264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdedb636a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13766727e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xcad8e240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11fe3846e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x14e86c)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 31 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1722dc4c897)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1035ff260)) (leaf 0x1ce31c43847))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12589a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a4b2)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xc3d8023c)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x118e2a26c)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xeedd63aa)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x14a864)) (leaf 0x78070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb8569236)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10ce12266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe45c124e)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x142e7e284)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd1d9c244)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x126e46274)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x110189) (leaf 0x153876)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 41 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xa213424845)) (.fork (leaf 0x15a27446885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10210418821) (leaf 0xfb5ef3dc)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd4da2342)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12a64d498)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbc571238)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110e1a268)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xe7dc838e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x1458da)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb0d5a2b2)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xd212422809) (leaf 0x106e0640a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12681c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x134e624c2)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x120890)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11ee3646a)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf25dd3b8)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14d86a)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 24 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 31 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x16a2944a885)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1015fb260)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd95ab354)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12fe584ae)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xeddd4254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1576a7290)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11b806)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1338b6)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe25bd24e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x122894)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf75e725a)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1776e72a2)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ca38c32863)) (.fork (leaf 0x10f18d) (leaf 0x2b5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f8ae)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd75a7248)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d653278)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbed7623a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x113e2043e)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xeb5cf252)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb3d60234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10960b414)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdfdb836e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x105177) (leaf 0x1408d0)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121892)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12263d272)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf4de23c2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15226444887) (leaf 0x14f8ee)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 11 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8b3)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xae12423807) (leaf 0x104e02262)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdbdb024a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc4d82302)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11ae2e26e)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf05d9256)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14b866)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb9d6c2d6)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10de14266)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe5dc4250)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x145e84286)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd2d9e244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x128649276)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x1548f8)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 2 6 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a24446885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xfadee3da)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd45a1340)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xd219431845) (leaf 0x129e4c496)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbbd70238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10fe18268)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe75c738c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x149e8c288)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x119882)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xa212423809) (leaf 0x106605408)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xdd5b324a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1346614c0)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc8589310)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11e635270)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1656c3298)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 24 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231444885)) (.fork (leaf 0x340580a012223044010) (leaf 0x63e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1005f925e)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12f65727a)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x11e80c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x115623444)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x148860)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb65652c8)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10ae0e41a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12789e)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13ee764ea)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xcf597242)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x125643274)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12d8aa)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x15226448889) (leaf 0x151872)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(finish h)⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 22 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfcdf23e2)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd65a5348)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12ce52278)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11d88a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11361f43c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xea5cd252)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11a804)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x108e0a412)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdf5b736c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13866927e)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xcbd90240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12163b272)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf45e13c0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x16ced229c)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1722d4548a5)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x131832)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdb5af24a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13165b4b4)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc458123c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x1378be)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12b8a6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x14621441803) (leaf 0x15e6b5294)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb8d6a2d2)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1288a0)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1438d6)) (leaf 0x1181fb)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd259d244)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13b846)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x17def42a6)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xf21a42c849)) (.fork (leaf 0x13a2344280d) (leaf 0x15787e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xfbdf03de)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd55a3344)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbcd722e2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x111e1c268)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14ce9228a)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb1d5c2b6)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x1921a424809) (leaf 0x10760740c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xde5b524c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13f8ce)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc9d8c240)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f63746c)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf35df258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x168eca29a)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1d232454889)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1025fd260)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd9dac356)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1306594b0)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc2d7e23c)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x117e2826c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xee5d5254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x15aeae55a)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb7567236)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10c611266)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe35bf24e)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x141e7c284)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd0d9a244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x17a6ed2a4)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1d638c35863)) (.fork (leaf 0x12223c46889) (leaf 0x2b9))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd7da834e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de54278)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xbfd7823a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x114621440)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x1660dc19813) (leaf 0x12a8a4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15369f28e)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb45612c0)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c416)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe05b9370)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcd593242)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12363f272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf55e33c4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x15224444885) (leaf 0x1706d929e)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 11 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 5 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 89] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3dc5f8b7)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xce12423807) (leaf 0x105603404)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdc5b124a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc6585308)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11be3026e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf0dda256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x161ebc296)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11c808)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe65c5250)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x144858)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x123816)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x128e4a492)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x12e82c)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x181efc2a8)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 24 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 21 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15229c14827)) (.fork (leaf 0x15a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xfadee25c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd45a1246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbb56f238)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10f617268)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe75c7250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14968b288)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x119802)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x106605262)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13466127c)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc7d8830e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11de34270)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf15db3b4)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14c8e8)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15229444885)) (.fork (leaf 0x1a22844888f) (leaf 0x2bf))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xffdf825e)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd8daa248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13d8ca)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11562326a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1546a1540)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb5d642c6)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10ae0e264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12781e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x13e6754e8)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x124e42274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12d82a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x15222442809) (leaf 0x173ee02a0)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2744680d) (leaf 0x158900))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd65a5246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12c6514a0)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11d80a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11361f26a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb355f2bc)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108e0a264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x137e6827e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcb58f240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x139842)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x16c6d129c)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c236450899)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e00260)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xdadae24a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13165b27a)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc3d802fe)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13783e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12b826)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14a8e4)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb85692d0)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12422)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x128820)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x143856)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd1d9c336)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x126e4648a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf85e93d0)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1538f6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 42 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x19231c24847)) (.fork (leaf 0x19a27446885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x18210418821) (leaf 0xfbdf025c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd55a3246)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbc5712e0)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11161b268)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x129822)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14c69128a)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb155b2b4)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x12689c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13f84e)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xc958b240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11f637270)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12c828)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14d8ea)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 21 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1722a44c889)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x101dfc260)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd9dac248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13065927a)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc257d23c)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11762726c)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xeddd43a6)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x157ea8290)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11b886)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xda14426845) (leaf 0x10be10266)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe2dbe24e)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1428d4)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd0599244)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x125e44486)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf75e73cc)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15226444809) (leaf 0x152874)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 17 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 26 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ce38c33863)) (.fork (leaf 0x11718d) (leaf 0x2b7))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfddf425e)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd7da8248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12d6534a4)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbf57723a)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11462126a)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12a824)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xb4561234)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x109e0c264)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe05b924c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xccd92242)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x122e3e272)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf55e3258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x16fed829e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x17e2ec5b8b3)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x105603262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xdbdb035e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13365f27c)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc5d84306)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11b62f26e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf05d93b0)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x14b8e6)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xba56d2d8)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10de14426)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe5dc4386)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x146685286)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd2d9e33a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x128e4a276)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf95eb3d4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1816fb2a8)) (leaf 0x17626c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1021fc2083f)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfb5ef25c)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd4da2246)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12a64d276)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbbd702de)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x110619268)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14585a)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb0559232)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xd214424845) (leaf 0x106e06262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x134e6227c)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x120810)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11ee36270)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf1ddc3b6)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x165ec4298)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13a25446885)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1308b0)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd95ab248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x12fe5827a)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13683c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xed5d33a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x156ea6290)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb6d662ca)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x133836)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe1dbc24e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13f6774ec)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x122814)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x125643484)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf6de625a)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x176ee62a2)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 14 2 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1b634c2d853)) (.fork (leaf 0x10e18d) (leaf 0x2b3))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12f82e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x124898)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12ce524a2)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xbe57523a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba15429815) (leaf 0x113e2026a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xeadce252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11a884)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10960b264)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdfdb824c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x140850)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x121812)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14f86e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1722dc548a7)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1318b2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdb5af35c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e84c)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc4581300)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11a62d26e)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xefdd8256)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x14624c45883) (leaf 0x15eeb6294)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb956b2d4)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe55c3250)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x145683286)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd259d338)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13b8c6)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf8dea3d2)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x17e6f52a6)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [69, 73, 81] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2344280d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18220420821) (leaf 0xfc5f125c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd5da4246)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12be50278)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbd5732e4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13583a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe8dca252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14d69328a)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb255d2b8)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x132834)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdedb624c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x136e6627e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xca58d240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11fe38270)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1696cb29a)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 16 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1722d44c895)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xca13422805) (leaf 0x102dfe260)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12581a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x130e5a27a)) (leaf 0x3d83c0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc357f2fc)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11862926c)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xee5d53a8)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15b6af55c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb7d68236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10c611420)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe3dc024e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14267d284)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd159b244)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126645488)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf7de83ce)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x17aeee2a4)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 6 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 41 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 33 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1021fc3c877)) (.fork (leaf 0x1a22444788d) (leaf 0x2bb))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd85a9248)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12de544a6)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc057923a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x114e2226a)) (leaf 0x10e1d9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xec5d1254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x153ea028e)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb4d622c2)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10a60d264)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xe0dba24c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xcdd94242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a844)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf5de4258)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x15226444885) (leaf 0x150870)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 25 6 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1c2364688c9)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x105e04262)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xdc5b1360)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc6d8630a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11c63126e)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf0dda3b2)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1626bd296)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11c888)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10e615428)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe65c5388)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x123896)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x12964b276)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x12e8ac)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x15587a)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 50 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36844ba89731282250c4978931124624346da88ad117e233c46f88ef11ce23a406784970f3d36d6498892f12ea25cc45288a701a212643cf4db19b5a36c44b84dad92c635ec4b24db19b6236ac6d7895f12c225244a58dad11e2244461689411b6724bc3fc8930985b30b44934dad9296252447387f311d136be6d58daf11ed36ae6d58da111c136ae6d58c2f11a136ae6d38dab118136c66d18db09b4f368c6d388ae9b47368c6bb889a9b47368c6ba8d9f110a221c43e887f10de216c42a87d110ad36c66d88da71b5636bc6d08c2f128e30b44938945126224bc45788c111a2238447b891111e223cc47388e911be233c45f88ad114a229c069849d0f3d30b66d78da31aee369c6d58c2f1b4236946168da911ea2214487889b125222bc48588c111e223444704daf9b5e36844714daf9b5e30bc4694daf9b5636bc4614dab9b4e36ac4594da79b4e35dc44e4da79b46369c4454da39aea368c4384d7590d235d44354da99b52245a6d8cdb11b4230bc6d78dab1aee369c495892d122e36944878c2d11ea238c46988c3116622744448da990fa1f6c43f4c2d922e239c3f888e89b4b245c47e87f511fd36c66d88dab1b5e36846178d771b46244c48a88fd11fe369444e88b31186234c47188f511ee239c47088d1118222bc44d8c2d10e2221404d887c985b21a4616886a9b4b369c6d18889111621fc4388cb710d536c66d88da1185e36bc6d58d771b4e368c6cf88f911f6239c47188d3118622c445988a5113a2224445887d10e6004442a885a9b5735dc6d5889e9aef224c6bb88949b6336846d888e49b43235c6c088d89b6330bc6d888d4985f231c6bc88c89b6336bc6d888c49b5f36bc6d588b5116e229444f8893185e22526d8cdb11b5e22e26d8cdb11b42228a6d8cdb11b4a22426d8cdb11b5221ea6d8cdb11b5a219a6d8cc231842214a6d7cda11b5622826d0cda51b42223a6d2cda91b4a21e26d4cdad1b5221926d6cc21183e21426d5cda11b4e22326d0cda51b4221da6d2cda91b4a218a6d4cc1f183a213a6d3cda11b4621d26d0cda51b4221826d2cc1d183621326d1cda11b3e217a6d0cc1b1832212a6cfcc19182e21226cdcd9b17d136765f38d9b8f662f926c8cd9115b936666c88ada9b2f364456c4d959b222b5a6c9cad51b231ea45694d8f801220740054d8d8012206c0054d8b801220640054d89800a205c0034d87800a20540034d85800a204c0034d8380121ffc0054d81800a1fb40034d7f80021fa40014d7d80021f9c0014d7b80021f940014d7980021f8c0014d7780021f740014d7580021f5c0014d738f6a1eac3e24d718f661ea43e14d6f8f561ed43e04d6d8f521ecc3df4d6b8e32002a6b4c7170015359e38a800a9acb1c4c0054d638e22002a6b0c70f0015357e386800a9abb1bec0054d5b8df2002a6acc6f70015355e37a800a9aab1bcc0054d538de2002a6a8c6ef0015353e376800a9a9b1bac0054d4b8dd2002a6a4c6e70015351e00586e50011351600586e30011350e00586e10011350600586df001134fe00586dd001134f635380069a771a940034d398d46001a69bc6a1000d34d634480069a671a1c0034d318d0a001a697c683000d34b634080069a5719fc0034d298cfa001a693c67b000d349633c80069a4719d40034d218ce6001a68fc671000d347633780069a37001c33680049a33001c33580049a2f001c33480049a2b001c33380049a27001c33280049a23001c33180049a1f19240014d0d8c8e000a685c645000534262a280029a0f150c0014d058a82000a681c53f0005340626b800a99ff13540054cfd89a6002a67dc4d1001533e6267800a99ef13340054cf58996002a679c4c9001533c6259800299df12c40014ced895e000a675c4ad000533a6255800299cf10d40034ce58866001a671c431000d3386217800699bf10b40034cdd8856001a66dc429000d3366213800699af108c0014cd58842000a669c41f0005334620e8002999f0ffc0014ccd87fa000a665c3fb000533261fc8002998f0fdc0014cc587ea000a661c3f3000533061ea8002997f0f4c0014cbd87a2000a65dc3cf000532e61e68002996f0f2c0014cb58792000a659c333001132c61988008995f0cbc0044cad865a0022655c32b001132a61948008994f0c5c0044ca5862a0022651c313001132861888008993f0c3c0044c9d861a002264dc309001132661838008992f0c140044c9585ae0012649c2d5000932461698004991f0b440024c8d859e0012645c2cd000932261658004990f0b240024c85858e0012641c2a700093206152800498ff0a8c0024c7d8542001263dc29f000931e614e800498ef0a6c0024c75852e0012639c295000931c6149800498df0014148800698db0014147800698d70014146800698d30014145800698cf0014144800698cb0014143800698c709e40004c6184ee000262fc17f000131760be800098b704140044c598206002262bc1010011315607f800898a703f40044c5181d60002627c0e9000131360738000989703940004c4980d20012623c0670009311603280049887018c0024c4180c2001261fc05f000930f602e80049877016c0024c3980b2001261bc057000930d60008053000530ce01f8000986300f40004c2f80760002616c023000130ae01080009853007c0004c27803a) (ReplayFast.packedGroup 6 0x3d4c2aa819b0f493d3e63d85b51e9e318c619874d1eae195c3d64f57855a1eda619c7090f5a0ab43db4c6398f63d2c631874c98f73c2c7798e4898c73d5432a865d0cae131c3d787ad0c22012c1108f511c86392463182fb18f63ad4012833f0f7605cc61982729eab02ac3e680ae9ea706f43d14f518bc6176c3d187a5033606f27a7cc7906d61eda7a6cc5702aa37b43d24f4b8e163d261b387b69e8f1e8c61e8c3703793d162d4858d0a92153c7a1c1db0f493d0639387b09b931e840878dc89e7f1ebc115826c9dd3011c77487ae9e7b045c08d879d1e770f7c28c4f398bc61e5a79bc7af04fe3cd6110826c9e67315c6b84f318f5e09bc40882729e5f1ee40f783491c853cb6348868b1add3cae3cf84a9104e129a794c6570da13c9e06b879e9e4b01e40358d6c9e471e8c2a485ef0b493c866e084731e3f39cc0544f1d83de078c0f887b90f4a1d7c3cb4f1b8f721d7c2ed87969e331ca43d84f17857e0b143d686570c6d3c56141874c9e27093c3d64f1189521e7a787c3a704213c360f4821a9e171cdc3998d729e1306ec3d14f078f4a1e7c24384a7198e1732782c47d090e1ef2781c1e9042d3c063cf8ebb1ade120c2544e6589e6399277fc403080e1ef277ec4c50982085277dcdc100fa164277cc79d081618541df4ef7873e3bd60f482149de71cf439a8d729ddb04347764ef183e607a475e8eef8a921e92776c10f02261e74775c4510b0d3ba639687a09ccf1e8c73385a49dcf114427285909dcb0b0c3d64ee383721e8a770c79f0982128a76aced516ed3b4e7698bbc9dbf3b545bc4edd9daa2dea76dced3177d3b663cf8ed7891a129a76acb731b0e2dd2769cbb91b1a2eea768cebb1ade15342c84e7f8a5239fa767c1ef0f4607bc0f481f30f4a15242d14e9b9d362e2a766ce9b17193b2e74d8b8e9d9317642ed85dd0f461ee41a481b89d8f1e7c25184a71a46336c6b74ec58f3e3aec6b7848309493b0e6c5830a9d83176c3074ebf8e4e1ec275ec5d10f493aee22084571add3ae60e087a29d6f361414c4eb58cba195c759c2550f593ac61ad81a09d5f123c06687a49d5b1e9c25c860a9d57094c3d64ea9856a0abc6b64ea785660aac6b64ea58bc6183a6fac7a50f46157c6fa4ea38a0604d43d14ea18972182a74fc15b066e05ca74ecd8b06760c2a74dcb871b122e2274cc3df1d2f13742914e95898e16ec3054e478a62391a749c31f06153a460f7821a9d1f1e9c07c82109d1b06340d54e8b8f62139c26d8e898e9a354c6af8d729d0f1e7403e811700253a1635a8d6e9d071ee43cb87951a0e343c3de4e818f2a1ee273fc5271ae539f62a4858e9cf7370422584471cf3035c022879c9cef15242c74e758f721e4469b87969ce700bc1f1879c9ce31d343d84d319a6239be66c8d6e9cdb34c46b74e6b8d5a35ba734c54b0b2539466e08e510352161a733ce411ccb14046b94e6388be168a730c1e303ee37c272fc3e90a31397603e80a89cb71e8408f81709cb30de43b687b89caf1e840bb8e5582aa394e0ad8d709ca3044c27687a09c9f1ee43ad8d5f0f2d39363d28765092a1742725c04f0f5d39261ce87b89c8f14d40ab8e459ae636346b84e4387361ee2720c7a309e6152c2d24e3f8cae19743d682ad046e38da71ec4e50896161a71dc7a701e6182a71cc60b0f4d38de12b87ac9c6b30546124dc59b8a2d52719cdc516a538c66e28b509c5f37145a74c2d985a2892716cc2d144538ae6168a209c5330b450f4e27985a2872712cc2d143536c66d889b09b6b36d44cb4e239b6a2652710cdb51325387e6da89909c3b36d44c74dad9b5a25ba70dcdad12d938666d6896a9c2f36b44b44e159b5a259a6d7cdaf12b9384e6d7895a9b5736ac49f4e119b5624f26d3cda71211383e6d389069b87370c4764e0d9b8623aa6d0cda111b9382e6d088da985f30bc4664e09985e232a6d1cda3117936f66de88aa9c0f36f44544d779aee2262702cd77112d35d66ba886e9c0735d44364d9f9b3e2172700cd9f10b537fe60b88469bfb1ed43b74dfb8f5618926fcc7b50ac537de3d983569beb1ecc0cf4df38f3a004c3e380149be3183c3d34def80361e726f6c5491bd237ae1a487a29bd315242aa8de7837e1e8a6f2c4e10b0d378e0f781e90f461e942a4858c9bc31ec4390871b1bb9377e0f181be9bbb13c427d8d729bb708543d34dd9812601dc15880ae9baf1e9424687650b99375628f8dd389ee14246b94dd18f5a088413f824e9b9f1eb432a865d0f5e3736110824e9b971ca439587a1021a37260c381709b8f024401480b49b8b2d2c6bf8b4c985b285c6be8a189b5f36ac4a18daf185936fe04a80970f4635b42308d851add36ae6d38dab1b7d36be6d58daf1221369e6e18da711dd36ae6d38dab11e5370e47388e91b8301ec3cf845501021e726dfc90d124624946d289069b4f369c6d088de9b4f369c61788ce9b4f368c6d388be9b4736f46d188ac9b7b22944538db79b6e1e7c20684130f3a01343d04db7809201443ce840f0f4136c66da8db1133136d64c58d83131936c66d88daf1b56261c4b98dbb1b6a249c487891111fa23c404c88e69b6b36b46d88da31b4e30bc6d58da1130e36ec4c4896f1b72256c4a08db5115a22fc6db88cf11be23ca6ddc97512e61fdc48b4db992ea25cc4a487fd129536de6d18da7185e)) (q (ReplayFast.packedGroup 6 0x3fd61f084e50a313fce098812b0f753fc656f861715c13fbe57a8af70c5e18a43de4fed811e02443dd4feb822e05ca7cbc06d00fe3e5a7f4c5a30f453f9e3d284931fcb154c75e4fdb8f4a17647ed4fe39b1235ba7f0c54f03361e8a7efcbf106962fca7eecc0f18213f6e2a48ebc9fb31edc1a783689faf07743d24fc180ee3f027eac7a7075608427e9c129024a1eea7e8c23d0f753f3e19c8d709f9b266c08d899c9f970eac3db4fc982f21f840bb4fc79366140c4da4fc589fe1ef27cfc7a11f3e05da7e1c2bb1f8300dc0544fbf877e1e727dec7b91ec63ed27ddc2b90f6d38de12887cf1c6d3ee66bb8dbc9f6f1edc15e836a9f571e7c0228faa9f6b1e5c3dc4fb395be18845704fb195ea2bdc11a82410f753ebe3cf8f2701b6021c7c64fad88b2116c6b74fab810a3c9a7d4c7990f713e9e3dc8793107a1e627d2c1e903d63df63c987b89f033e047be4fa38cae1b427d0c7af04e21f5413a4f9f8f421f4c0ba4f9d8bb6178c3d28f9b831a1e8a7cccefd09513e5e17982f71ad93e563d185a510621672775c4e51dd53e4e07c8f791d4e3e467c3809301553e3e35b86d29f1b02e40608d6c9f171e940ec8c4703b93e2609681271ae13e1e7aa80a90fd63d9a7c2c34906cd3e0e0c6819b0b213e060fb85dd0f493dfe0f981f90f4e3df62f287a29ef7013c06b4f79811601b40594f778d1e1a546b74eaf81923abc6b64f758da634943684f738886154c2c44f718f3e03643f780da9eb31e741e3882507813d8e7b187590f453db63d1819b037d393e38f8d729e73195432e8f4784da1eba7abc2bd0f6d31ee101820d030e16d42c6858719ee13a427284e109ce1e7463d8f571e8e3ce43dc8f0b0ec21d3442087af00960cfc7ae81731962393c3d7871b1ae636346b8822f04da0e243bf4e4f98ae05546f487a49e733ce42a487a51ebe0ddc3bf4f399e721dfc3b383830f493ce67ab8f38989f04dc6b84f6b856e35b279cc37518c61e8c7a6c7b70126022c6b682b706d53b866db80451dc13bbe77787a29eaf3d5c3d185490f4a3d7c7a687b90eb23c2c79c4f4d8a921e942da87b70f3a0d1c1a2838106fe1c6c39587271ae639943d787010a36012c0b98f4d1ae23dbc74987ad07da004c7a2c06d1ecf01fc6b64f5f8ec20e0c3dc4f578f6e1e741a88f6306920d3c3dc8f0b1eae1d347af8841033a1ebc025833f02e632c43b088410f5e0cfc3dc8f0b0f6e1e5c2f186571ece1eb27abc7010e3635ca7b3c79d009608840b98f671d2635c263dc5b50b0e13943ce84e709c213a42c68cf7040631ec7ab87b71e8a0d447b18349069e1ee47858f5f0e021c246b987ad1b1e3dac3d2819b03ba059c0aa8d71044e3a4a7afcf0b0f3a1d3442087af00960cfc7b081731ebe35b27a2c1870b6a16343d185490f4a080c2a781dd02ce05942a68f4518f63d5c2c384e50f3a139c2748cf70416313c3dc87591e16178c3088e751c9e35cc7b6870118ee3d643a64f6d8f4635cc73287010a36167c3a6846710823d547b08dbe989f15243d282030a9e07740ad816702aa1e741a28d71189e3c2c1068f6f06160d847b64c4f840615242a787a503ba05540ad83451ae20d1c0b3816502b21e740c58185041a3dbc749830b0f5a0d8475f8c4f1eda3bcc1cc4c4f8f5e1e746478c4f1ada3dc41718c7505da37cc3cf865709821b4c17f87ba9ee3361403f82989edf08bc75f87ae9edb0d94385831f0e9a195c3d64f5b84de1eba7b4ce5303b93d5e63d85b50b0e139c27284e90b1a33dc1018f570e021c246b987ad0f6e3da43d1819d1ec60d241a787b91e163dac3d281dd02ce3d6a7b5c7b90bb61da43cb4f5b9b1e1e740aa8d71044e3a4a7b4c5b50b0e13943ce84e90b1a080c7a285490a9e30e462287a503ba05947a7cf4f0f9e37ba7abcc7b030e16d42c384e509ce13a42c68cf704063d5c78587b91ed21e8c7a285490a9e1e9405c81dd0f3e05947ad851b0b2e13043084f6986921eda7abc5b50b0e13943ce84e709c213a42c6874d10821ebc025833f02e63d5c3d1819d0f6e1e8c1a788410f5e3d7419f879d0096195c3d6822104e632cc7b38e931ae13d9e3ce8c5718b63ae461b80149ec70d4c3db4f4f8f3a30e4622801498f7061c2da858709ca1e7427384e109d2163467b8203041a31ec7a38f4f0e9a21043d7804b067e05cc7af8f631eae1e8c0458c629ecb03843cf4f6390821ebc025833f1ec23d8c6b64f618f5e3d7432b87ad044209b464382729ec721043d7804b067e05cc3dc88410f5e3d7419f804b0b6a195c3d6822104da09cc6598f631ec21eda7b1c2f10f3e130430885e31ea2024c3d14f618f5a1c6c6b9877f1b1a1d7c3d281551d2635c27afc8410f5e3d743ce822b1e7e09cc63a8cb3002a195c38d8c5b0f5a35cc6c687b71d2635c27a7c20d030e3d1c101818b030a082c7a74f478e123d2c3d682bf0f6d3d3e2da858d0b0e33dc27484e109ce13943ce8f4f18f61d3442087af00960cfc7ae86570f5a08841368273190e3d1c6b68c75005a004a7a3c5b50b0e13943ce858d1eae318c7a38c4100293d5e2da858709ce13947a28f571eb6146a7aec65905061eb27acc8410b6a161c27284e71e8a3d5c7ac851a9eb71e7461c8c45005e37ba7acc7af0f3a197432b87ad044200cc136801318ea322c61c8d6c9eaf1c6c7324c638f46) (ReplayFast.packedGroup 6 0x1e7a87ec0dd0f3d43ee06f879ea1f309c43d750f79b0a0a6287ac0190f3943ce009879ca1e335e421250ef8c6e1eb2876c6390f5943ae31a87aca18f35a486350e98f3e439e26084a89c8f058472350e58322157c3d150e38f4a33e467d85d2a1c3148c74c83e30151437e08b8170a1bb1e84828817102b6055464c8d709a0f341c39c87bca1b701f465ec02d015139667af8e590f4932d665a8cbd0a3d43663d8874d0e4a3c2a86bc7070e0635ca86ac08b012635b2869cd850ced43460f181ef0f4a1d7c3dc4f338f460c7c1ae8f33037d433e7f0818d0b11433639f87410f79432e3db83a321930d2483450c79aae41227fcc5ab1cca148283ed07d1ff143166be81809aeb35d444150c3944e28a2860ca27145542fe5138a2ca17b2a0454250bb95022a1a85cca81150542de5538aa8a16b2a9c5555007a00e2ada859d007157140168028b6ca1632e445c95003a0062ed2800d00117893ffe7ff8bcca15f2fac5f64fdf9fbe2fd27fdcffb180542b65138a2ea157289c51850a995022a22853ca81151542965408a8ca1472a9c55650a1954e2aba84fcaa7156142768038abaa137401c55e5099a00a2dba84bd00516e142565c88b94a1272e445cb5091a0062eda847d001178d42367ff8bcea117289c5195089a00e2afa843cffb180936d66da89aca10b2fac5f750839fbe2fda840cdb5135d36c66d889c89cbf16e472f507f990631dc057507d86961eda74bc02d00723a5c3ce507b86820d0c6b84e4b8f421cac3938e4b02e541e63d0872b0e4e392c0b85077875e0eb43de50759f1a076a839d06520b941c639487b0a0df03e407d883f20563cb2836c4e509c21e743d080451cb541ae272879c9a4b1ee46928d290f2941a61b587b6a0cf13bc26f8d72a0cb1c2c3d8506387c20fb43ce906180ea02a282fc51b19e6146282ec3650f6d416e82b8dcaa0671394819505987ca0f643de50579b6e013c25150559aae35ca829c0831ad9377e6ef87a2a0a305d43d0504f99ca35ba826c6d32097128c2538d391d75412667c8d72a08f39942d0504589ca1384274879d0f4201140b950439cca148a820c7a102ea05c408e8e46a07f1d3c2c3503d891a3af2815c6ad0da5347e2c88ee709c2396c3ce4d279e16405c814c54b0b2140866b48d72a077152c2c550358f720ddc3d250198f6e0b041c283650f620c9c18f831906d6403c1c388210712406439387210e361ca43d090350f3e40ec77e874d0d7e3d8c3dc837506e60ddc1a48347069635c43d287a31b0640847328d7320521bf4241848d1a4e35bc6c28d1f1ada128c6d68db71b3e13948154f639ec60e443cc503b871e40e63dc90111f7940d63db82c1070a0d943d883270e9a1edc160838506ca0e241c387b11042403c1b583270e361c8435f90310f3a40d43dc8f631f5140d61bb83490f4a40d43d150198f6e0b041c283650f620c7c18c90190f4a0ddc1bd87b91ae2360c3908f0a99bb337475e503799be338475e501b8f46157422c85b30b4540663db82c1070a0d941b5900f20321ec4193831f06320e1c1c487290e4e1c8438d87a10f5e013c8178caf1ae2360c78587b906921e8c81a879d0442042c13681730496406a81ac4e5206940be81787aea06b367c73290330a3e0f8c0788077015140ce2d98f3aa06319543d78047204940b62a48590a0331edc160838506d620843cf90190d823bf41c787b91ec640443ca50198f6e0e14160900f06ca4064810879f0f620dac814902d1b6e128c68f901f0e8e3dd2816c2c1064e408481487b1063e0c648164dad80de36b2816c79f070e0e2439487270e421c6c3a387af1eea1b4c80f8d0f1a3e128c8158405205a35c4657902f84e2091c137502d9b0635cc39d8d571e0a0f5c272851ea0571ebc3d0879d005a08841378caf203a35c2814c79f0f620e1c1c484a91e56129c6e0879d1b6e00b40568c830e4e1ebc110826f1d6e00646489027988235b2812c6551e72408e11087aea0431e7c419868d0d26407c22384a8a03f120c2468d6ea03b042c0b9901b98b6005a80cc7b705820e141b287b1063e0c641b5882107121c9c39087af04fe03e418186c3071a1ee47b187990f2a3c2c8088d83042a35c42ed837b0f493cde3d7804b1e6d405e27384db1e15405608b879ca0270f0c3ce501183e217e43d1500f8f6e0c941b2500d8f4635cc73285610b49402e3d782df1f42402612c8e1384be1eea6d7cc89192a037a700cc85191e037a6cfc5ab1cfa14843a78e649b771e7400987c9002d36b60848197035535de08b81aa9b7b130426282109b7303146b64da99b52247a6d8cdb11b6b36d46dc8da71b8636846178da31b7a35dc6ba888310fa36b44c189731c1e027c47e4db99b7236ac6d689831b76247a6dccdad130a386c4c18db912ad36a66d48da51c1e24826d4cda91aea220c6bb8dbd1b4630bc6d08dc31b4a240a6bacd751b3e37fc42288431c0221543e588569b5b36b46d78e11126224bc70989490ff2252a803d0070f4a40243d38ab503d62aca803d0070f722ad42fa8ab2a0132ad47c08ab2a00f2ad47bf8ab2a00b2da46c28b6aa0072ec46c58bb2a0032f0c3d8870b17813ffe5e48d8f17953fee5ff8c011ff63ff63b387a49ff730047af8bfe9fbf2fc45f98fdf1ff33d8c3dc4fdf9fbe1eda7fbc43b1add33366668cbd0f79))) (q (q (ReplayFast.packedGroup 6 0x44628ccd07d20d1465e018879ca32b0d4483451938f6e41fc8c8c2b12221463e16087b6a31b2c3c5944da3961e2c9285ccae315f1364e5718afc9c1338246c95089a112364a85dca5321753b3676690b8a11b294c85c50c3a18628ea847d0c3148140064e789e89da7273c4f74e1d934226e2710c9a1137d385670a8e20a10b421470e4ecb9c2a3872704ce091d373a6c766cecd1d963b4c76dcedb20023ffe7ff908ea09b3dd48264fff9ffe4234842cda9210935d66ba8da29c1f35d47074da79aea369a8bdcd7522f538266ba8e089d3735d474d4ecd9aea3b32765cd751d953b4e6ba8ed29db735d476d50019aea4002847cd75211d3ffe6ba8ffea11b35d484650859aea42127dccd751f713f7e6ba8fde9b5335d46d4517d9aea45f28c5c6030ee946263018626a30f1af433051858ee6159a8c1c773083146061ad8358a2ff1dc42ff4dab8ee215926d3cda71b5545ee6d38938a2fb369c8be4e0f9c1e45ea7dccfb912693f7e7ef89349b47368c49a517d9f7224ea8bdcda3127536a66d18da8a10f421c6055099a10e30226cdcbdd1b3542468488bd4a12f425c84c5179a12e2e826e2cb351b89389659a8e24a2ef2ccc712517596122c728b9cb07163945c65848b1e9b233644579509f9b222bc2855d0ab15e14296852909e9dab3b5484f50b3a14a42ca8b7ced5216537fe5268a629c0b292c5314e07949a2992617ca4b14c930b64fc8c2ca15f27ec61650b193f642c26d8cdb113c1386e6d889de9c23384470d4dab9b5642ba7dccfb91235368e6d1891a9fbf368c7ef4e0b981a3042701c8551c05368642b8e02a10721548414e0d90ae420a801d00317a5426684c8ba29b8742645cf5005a00a2e726d1cda31205369e6d18da69f73368c7dc508797fa421a7fdcbfb1ff5366e5f18d9a9b3b2f846ce50919756424284bcb61212d37165a48dc49c4b2d1c6e24e33968a38ca860cb431c6538c65a08e30a17f2cfc7184e2f967a38ba856cb3b1c5d36465688d90a1572b3c6c84d99959a3662845cacb1b31365e5648d96a00f2b1c6cb4d95958a36526c9cac31b25427e552909ea1672a8c84f50a19542428284eca9f2141428e54e90a2a1372a6c85150b5953242d285bca972169382670490b6a1132a4c85b4e099c122a52852ca7f21493b5653e90a4a14f29ec8534edf94f2429a854ca7721513b7653a90a8a17729cc85d50bd94e242ea74dce9b217942e653690bc9c13382485c4e9b94de38267048a509d9b2954704ce0914713b2e7048a3c985b284c61650b1942a30b2716ca111c5942565078e2c9c5728347155093941638aa714ca091c51389e5038e289da73b4c71350c39406389a704ce0921853b4e5028e099c12279a76dc9eb1c1338244e6500193a2382670489b6a11f26ec704ce09133d3ffe70489a29c4726047114e2192fe388270fc97d1c4142368468e1e9c3b25e470f4e099c123872846ce0912f5386e4ac8e1aa15f255c70d4e1992aa386270bc9531c3142168428e169c2b253c70b4e099c123852842c9511c1338244994da99c1224da6d3cda71b51383e7078da89c13382448c4fdf923a382670489009f7338244824d759aea3ee271acc131c69380e4218e02a10721147014d9b9b36420a6cecd9d1fbd366e6cd90849b3b36748575091a1224232801d0031ffd4246848908ea007400c8005091a1223b6a801d0031da542465d79090a0072eb48015097a12e424a84cd0992129401680290b0a12f425c7655099a1323b32802d0051d35425e84b8b84a13342645c15005a00a2e0284bd0971db9426684c8edea00b401476a509796ce425a84ccb65213140165b19004a13f427c84450a1a142426a851d0a3213942d685a90b2a16f42dc80350b994d642e2616cc2d211538b671690aa9c5738ac8564e299c5242fa713ce272181430e8618a011c4938764bb8e1c9c2b253470a4da39b46370a704ce091c19368e6d18da09c1338247054da39b4630ba704ce091176381c4408e049c07380c6ff88589ffb3d7c7fe516d8d321eb28b5c3e907da37040544f3386323cca826d04d0f3d3a5e01b8e96a2d31ca43d84e899d121ec2745c5131d15437e86f87a0a0f31ca483c506387d2418a79ec10d1e793ba60228ee89ea33e047a84f0f9e1e1e9a8b3cf030f4d3a4e6c58e929d2b3a543d34e9f9d3e1e82666cdb70829373e32b8dce9a07340c666516586ca1eda700ce010f3d36be6d7879e9ec71d847b151638e9a1ec28b0c36b0f6d457e30787a69def3bdc3d3515d9b120b628adc1df0f4945660ec87a4a2af0e5c3dc51558baa1e928a9c60d0f4d35f66be8546a2a317343d2514f8b9e1e928a6c2730f5d452e0b987a0a29309443d6514786ca1eda8a2c7910f71450e3c787b8a28312a43cf513f802e1e7289ec59f0f4544ee2e987a4a27316743d151378b4e1e8a89ac5a50f4544ce2d087a2a26312943cf4df7a0fa37da897cd890d5144b66c184d8a257360421b4dbf811a36fa894cd8d0df935ee6bd80eca24f0e643dc512583ae1e92891c3950f71448631d87ac9af335e402a511f82ee1e8288ec2130f4d446e0bc87a0a23305c43d0511784321e9a88ac2170f4d444e1b787b6a2230da43db510f86da1eda886c2110f4d442e10a87a6a21314f43d05107894e1e7a882c4a30f3d440e1e3879ca2030f143ce50ff81b6) (ReplayFast.packedGroup 6 0xe8c1af87b10f721c8438d87090cae1b647388789202e1e0c7fc87a30efe15f42908dd3250e4b0e0c68de6a56b1e9c3d887210e361c2432b8e71256a43440f181f1257e15f42c192870a414ad638d87210f4616ac7fc92810ae2405c6a987b91efe399a95fd0d10efd4aee3db87a701e24a143d7833f009e01dc05780a91ce64aec88b910b031606141d187b10f721c8438d92bf256a1d7c932857d255e14643d1870901161eb4960d2a325574aac07152bf8f6215dc95ec4db252241ce3808d72a56b01dc0548e73015e1ebc02792ad0e121eb495a87a5031a022c9558f42a55b1e9465687a3031a3f5c0b18e8ca57701dc3d380f1015239cc95d857d0b061ddc956820120e61462956c7a7221a0e8c3dc87b120224ab428c52bb8f4e03c403b80a91ce64a143d787b10e361c8495b857709ca136c3bf8e871ae643443d687030f464ae6901851aa56f1c6c8fe92b58f4616ac94a52a385da0b7c94490d52546464a959cb15137a2cc44e990c113da2d7c7139179147e424452b8ba9217a370c85b8b5d1b2a42fc5728b2d15f62c426dfc45f1b7d4ac68639150a55f1ee465685ed255b41943a29296a5571ebc03b8dd92512476c91a52a9a1060ed470152a7812a44aa952cf8d21f94a8e83292a1995a1e8a94fc7830db132b628f88370a31327664e8cad1ae14a7679387f901c54a6e9448f26a5334a2407150fd9eca1f7c87e52979f7a444294ac5230a321c14732526d94ae49b2949c2bf0f594a463d88e7320d614643d690170cae39c2947c0a90cae41ac3d6528d87c239cc3d6928b857e02a2944c2df05da35b27e9c7630eb63f4a943d0e320a94a1639387b0a507139c26d8d72a5031c6c390927f9ae6136c7fc4d79850235e2905c035241541ae739802d20d6146293ed0d5016549ee5918263164149e627a912ca4ef435405752759cda44ca939cd891ad9491667c8cfd248949c67398dd59baa3b8a937c8fd08be23fa925d0b71c2e42f470f8a57134a28fc4de924aa4db42f485b526b8f4643547a983551ad94976248925ca4d3374c6f35267830e1e8439487b0a4cb1d7c3bf526385b635b2930c7a1008a437a92fcdd31b1e3a8a91cd23910f9467e6c98b171662430485c8b13165a467a92eceaf090a496e6c38d6ea4b312fc3de52578c32434a92ac04100861eea929cb990d762e6a921c561248549463cf8dc100fa4414204879ca49f39ac740524da0221ee27f1c4611fc635b2925c9d313da389a924cb2304c22c82923c61d21d549168a8912d09ea3c12921c3b122594906723914aa47f36dc0279130a47b10fc2298d6e9d631ebc913923710123d6a7aecf5d1e8d3976904851b0f3a39cc72e4ce18eba1d6c7329135227a33846958d6e9beb2c0458a8b3121822d7c8bc90911752370c5ae90bf16562cb45918b211622098457d8d6d15ee090c57a4e6d9a7239b262fcc5f18b207ec6fa8eb103f948ee79591070f3a36dc6e452399ce621fa91bc7af21f23d1c10e9226a46b48d405f90d4a46b1ebc048808f244e1eec13d90f8a4671d7c3bf5231832206348a852259e161374912522f87c2147a916c191031a3af2912d0c70a5e4892878c40521e148ae27a851ea45343342f88fb4a44f0244047900921a9489628f922387ba0f5c8665221866e35c290fd077225948763d087270e561ebc88c804b20ae486e228879ca3fb43443bf4fd38f7246ce0f487a4a4331eb43d0921900821f8488f815b02a246cc0a791df1fa6395c13d91fca4331e8488c911b1d3e0cec0ac81511ae21eb48d98fd1229209ac755521780ea41ac2c34e139eaa023c04887af00963cd4016822104f63e447098f5aa42b02bc3ec80b2a42733948a0521183c61e92907d01f0f4a35bc0c684851e85483624884851add482e01487ba9cf3110c73c52098a42208c28d4e878f3a00b4110804b1d0d481e3d28193240b05547eb52038e361c8473252018446404a8f8c47b23e147fe89e8ce1226947f67e89148a3f7366c84c51f988fe12243de51f787ae1ef28facadf04462b828f9c9e502ba278a8f8c4810f7947be110804b21e547b63d38f7f074a442a8f5c54b09b6163a8f4d01f0f4a06546728f43092235ba8f3c07d0f393f1627c8fc4a3cb42fc5d48b5d1b853db66f48f6d0f49478e0fb8f6c9cf739ec223879ea3c3176c7ce87a503ee379a8efc21f1d8530ae6ef8f53185631343dd51dd8a6a14c46b951db843a43da71bce370f5947663cf8409088a44128ebc64f0da1475673586d4a2af1ee47bf91569ea3318c7a88f7f0f71474e61b8c831ad9474651a8fe1146d473e5ec8ef317ad313e4da812f13653f461198fd09cd71acc7354ea39d46313a79ac7af00963cd28e6c931018624ba8e5caf7047e2bd2652cf53194a3ae279acf350f5d47267858fbca38f33dc67a913aa38b33dc67991349cdb337c73651c39cca146a8e0cd5d21dd466e6db919a9fef11347fb51bf8ea63c2a8ded06522c946ee3848e5ea3730d3c7a451b78e3a35ca8dacd730aa2149c89d51b386460c746b851b197b21d0c5eb51af908239c28d6c22f1d8546ae1138ec29fe73c2c7be4fd39fa63fcc6b851a9830e086a8d3c7a5234b391c89d51a3834e379a8d0cb05160245dc58c8b15165e2cac860919fa17e2d7c5ae91791b862ea484850358bb2178c81a519d9b6e14e48a5519b8a72)) (q (ReplayFast.packedGroup 6 0x494c9708ba5158236dc021923f20ae3ec49818b0315222c6484d8e25200e2ba4982530399d21ec439587290f7240440e592330ebe121c88f92fb260613a46908fbea60b2c343d68b7d00863ec457f8b15166243045af917921222ea46e18b5d217e2cac590924925d2099c1348d6d047200a475952fd8f5e1ec439587210e521e7c3dc87a524661d7c97e53038f721ec49118f7d1f7a1b1488890651ce14bfe3d392850f5e1eb43d8871b0e4244341d187b90756445c80880a91ce600b43ce92ff03c61e8c2729042a60305640209050a5ff1e7439587210e521ee43d292330ebe114497ec75125f648fc75e90510aa64a6463152fb8f72120c80f8e6b25f3349497bcf7d0e8e1b6295dd2bb1e321e8297acf190f41420e84183b31c054bce3998fbca5e32b7c30e8ae0a5df45244048eaaa5db3cb486992eb9cd63cb436c52e996462c84132825b0f754b9e18d8d70a5cb00dc94552bb8f4e03c43db92bb030e445c88683a30f7240443d892850e521c84395871b20f21ebc0868113020e0444027905125c6370497287510eee4b5c0f1815b0f4635c46c68d730a9616ac2c852d7a5ae1ee2970cb590cba2d5a971c7a701e21ec439581870e524a143d7804f20a241e408881070e42445c88683a30f7240447ea92e325c21d1c3a887772532056c0e38d7101c60c6c8c992891b0239ac74086d920fa0b1488852e59b82061c83c810d022639442c492bf10721e8a971c7a701e21ec439581870e524a143d7804f20a241e408881070e42445c88683a30f72404497087510eee3df47358d812596056c0e38d7101c60c6c8c99288a5c30434087879d02264afc93287a30f4a071c87e8eed08a24b7e41c8588a5774aec96f52dda5ba3df28dad1b50f494b7e3d087290f614b766a98e80a2bb43447e987a325b716ac7fc85910a964b62905c0c51e493c7e86892d11e3d35ee1a88f52a5b31c043828d72984f26d46e989b2a5771edc95d87b1250a1c84395871b0f5e013c61387510eee48d46e0807500d61e7427292d9057a0ac415f82c51e4a4a243d687090cae0f8473886d11e2e147c8758d550c3a35cc7ad8cfd19263d642508f70a5b301d43ce84e500d601e46e087a701e24a143d7804f0f621c6c395872125b2419438087090e8a41748888d730f5a0e8c83e8fbd0f723ea480886bb1cd6445c2ab83b1031606142c885ab0a2e1e8c809835104463c949448f5b1d62096412f8c93015635ec90552d980ea1e74272806b0f4e03c494287af009e1ec438d872b0e423fe43d190cb0f724b6488b910b031606141d592711e4a4a2496d8e710cba195c96a90f90f5a02ac12c825f192632340148d7b0f754b6e3d7806b25123c9403a879d09ca01e46e087471e164b6c7c692cf22ba02ac739851f19fa13d488184a10802101486686b90da545763ce87af244e3ac48ae8f5b0f5a1aec30e90630da612847df52db9e161e942a892daa4e349c43d152db8f4a01d43ce806b1e4a4a2496d85f30f12489436991510936031487f52db8f4a3af489d80c5244a11f47b852d98e361c847fc87a321961ee4395872901e2078c0f892cd20d24444100907920a2326496bd2992596318e7358f7ca59b06cc7de80ab250e39cc28f52998f4a1cdc78591dd0aa244ea91ac7770ea21e9c07892850f5e013c3d89235057a0ac415f82c5056e1eb438486571ce21b6481c87a32532442c1d187b90f124b3281cc7ad0e121c6c39085ab24064b1494092090a3613a46aa879d1ce643cc1189120a53307bc0f887b9259b39ac6c092cd253148d63d380f1015e02a43bb87510f4e03c494287af009e1ec438d872b0e4248d488b910b031606141d583a30f724af43d1808b0126025494480e31e4e4a7496a90390e121eb48ed8eb0a07339cc3d892911ce220d42bc856b1e16147c67e8cf9225645447358f8d0da6476c87b84a10f5a08ac7ac52358eee1ec491a90650e8a417488883a3207148d673987770f621c6c3909235106a4a4428d87b9240607bc3d1523581e23fe428c87a30ad6022c04981e303e24a2483ad29d1d79309e3db87a701e21ec461382bd057e0b143d687090cae4a7e73887b10f4e4a7c3dc83a322164afc0f487a30f4a16ac90192811aa63c8a613d2bb0f6e309c03a879d09ca01e46e087a701e24a143d7804f0f621c6c39587210b0e16242d587a3257e445c885818b030a0e8c83a87010e1235cc3d685510ab21e947a180d51f1a48d41a88c62a0eb1ee4272871b0e4203c43bf875f0f4a3f8495b9074a0e72bdc11d8af4a56f3fe43d181e324e30d4404992710155309e3d380f1015e02a46138e730f4e03c494287af009e1ec438d872b0e424adc88b910b031606141d583a30f7249943d292bd0f46022c04780932512038c79380bd0f761dfc96a90730e121eb413d9236a0e739cc3d892911ce220d4839851ea5ab197432b92370f5941ce3a38f0b0f061b4c67d849f0b114af673987b10b564af494a52b78f4e1ec438d8721257e1e8c95b85ab2406136c839851aa5a73e343d2529fa53e1dfa968c5ab0f454b3e9448f8d21fd4b367c68fe6a5971e942a991a4a593152c6b94f1fa1a23f4c3d192c51cca1eb429182bf1e3d4b1e73287a2a5774aec78c87a0a58b16ac7fc8e65256b20b429150438b56410a95dc7b70f4e03c495d82bd057e0b143d692b52216) (ReplayFast.packedGroup 6 0x401c5768ae922ea4c546eecae51b2a42dc85a8a8f211a474486151998f6e1e9c3d88f1f22160e8c3dc91b11c6a382c1d592850f5e1eb48fa82bf161a2ce438d872b0e422f7c95d89490f3e2b0460390db1d0e4c5c8cc920317f242646cd8ddd14ce3f343d284510b564af42728ff901521d1496c81a70a963f5c2c9815d0eee1d449218e6b1f4d3f3639489ff139648e46d389731c4642047e689a9138e276c7e389c113ae27dc84a8e1b215e1ee45be872b17a21c6c39089170ebe48cc9918f610bda45cc4f8917b1b061374954855b2126385c9578fb9146e29245218e1f251a3b2c7038a61134a020c0378e211c3a3b7c4e990011da642948618e27215628fc52e8a591dba42f485090a32116401c5768ae922ea37d45728d95216a3b349378ff90ea239ac3a28f7c9bbb1eb43db87a7250a1ebc74387b123323c7c88583a30f720afc38d8721257a13947fc80ab20ca06dc88851998f6e1e9c3d8872b250a1ebc3d693171e3e442c1d583a3057e2c3459c872925fe06140c58bdf257625243cf8ac10f4646646e0808300de06a40d38ddd0f4a3f5c7a1816502b605649908f33069e30aa6eec7a30e564c5c3dc91b11c6a382c15f871b0e421ca4603875f246615f43a8857517f242646cd8ddd1cea4c84986c34f261939d60b2923f0ff607826eecf61262e4c8c74384e50f46497c6ee8fcd0f720afc5e889ff151e39d48328745222241f47d486b30d5a483c91f924122a139d68fa8a69139648e46d389731c4626a44e089d713e2424c521917b1c2e387c4d289bd13a627b47138a3f14ba3b7484d900715d242044e389db13ee42545238a611c3642bc7038edf214a42ac84e908b15da45d43d182bf16fa245c938906b1ada02ac9248095262a23fc5728d751b2a3b2c85b8e1d217a40048618a589ec324c4247892ea4f341dc93c525f936a497c4d94ddd946a064451b524ba4962b928ccc7af1d0e1e7c3dc82bf0e361c84054928d23323a340c684e902c607847eb8451091e1d7c91991311e5615f42008405096a41ac29190650e8a4b646ee911109ea1ef483e86b71f5146663dc82bf0f5e3a1c94680a90e361e943af92330afa13943a8857520d6148c832874525b2444467c907d1bae45447d486b3241d3c7e3db87ad057e1e9c97f87b104023c7c0f481ef0f4a1e8c90185ab23323c8a991c9e51c8e278a78fc7b70f4e4a143d787ad057e4bfc1008f1f1b821ec439087b920224b343d193230b56349c992879d1eaa012c7b0913da0ca41727b0c7a30b561ec490187b90e564a0473887551ec244f473a8dbea64b480c9049065228d4c8e3db87a70f624bfc3d682bf04024b343d192030b56451c8328e5ca643452c74f81551ae1317e0e18c5ea59b1ee4808871b0e4243440f1931f0e8a405c9669068a63f43443dc90111f7a41a28ded1bd0a3d3c7e3db87ad057e1e9c3d8871b0e4202a4739802d0f3a3c7c0f787a3263b1394821531b877a434a98ccb9917364c1e17e82f91ad93c7e3d687b7057e1e9c054802d0f3a39cc05792ff04021ec438d87210f7240442728f1f20861e8c0f181b31e96147c943d28721c63c746ad8d729beb494c9708ba5160a2c6471293151bea2c8c9838b20a62f0c7c08c91dea62b2e949709309a4a64682983c2631ae14c4e47e809511fd30ae3d68ddf1ea630ac653809b04f6452297fc7b70f4e44341d187b907564aec3cf92ff058a1ec415f87ad0cae1b6435986ad222e4a14394872b0f5e4c4c3d193071b824c243ce807d0096396c2d59314a6131eb4395872926124c2c88c53078f5a195c36c93130f46480c39587290f721acc35687090b563aec983879d0096437c72d93158b0e1d447685307a51a4c1a989c7b9202243440f191fd1fcb1e943dc875125f63f9473553118802433289cc45d22714c3e86e83371ae20554085911aa61b0c648884d79806a35e2964cb23101e2c82925d24b1b29348635c84b50da549661d783ad076239ac7d286d30e821cfc25a9258985b39ac36952ff8f4e1edc88b910d07461ee480892bb07561ec494287290e421cac38d87af25fe30b469081e30f464c24828911902aa056c274930b0f3a04746b885ab1df63634964530b89d21c241f08caca613480c384804b0f3a0f842d5930789ca1472690cdc125f930b63d387b125fe1c2494287af0e561ca488683a30756445c3cf80a91ce630b40f187a3240616ac28e84e509d24c163ce804b22314c0e21f845325d545ce3dc8d731e1645ca616c7b10e121ee480887a524661d7c3a892fb1d7a15ac94852ff8f4e4a143d787b10e361cac3908729222e44341d187b920220eac4a4879f25fe370497e81e30f4616ac6168d2718c6446468f84e90a96161c6b9877722e71d547da4c638f72012c91f879d1dd63b9c3bb875119ca318a616c7a70f621ca44ff91f3139648e46d389731c46420488b81e30f463f1c4e289db13ea425470d8c2d23a2291c7038a670e564a143d7930103ce079497f8dc10f5a47d45868b39221a0e8c1d58ac11f9a436c743808300de06a44d49119223e270402181c70396275c7d8892f152227c48bd916f2126385c8558a431c3e45cc53089a51dbe26f484e89d3211627b45768e27260628fc52e8edca6071ec43dc91b117be38d47058c070f4e2fe484c8d9b0e521cac98081e703ca1eb48fa8b0d17a2)))) (q (q (q (ReplayFast.packedGroup 6 0x36445be92530cae4b843cf8ba5122e49947b0857922f6385c70f89a5137a274c4f68e27147e295c85e90a3200e2bbc988879d1c1a3d540488095011e4ba447f8e091d3642d46ca8aeb15ce2c145809171163645dc98a8b0b23ea467c61ecaf710162bd2988c73f0e821e7c8788f051e5644c425a9310a1e312fc8784ddd96fa405c4ce91b10e122f4459c87af12e62524603851f1ce60f841f383db22d62fe405480ab0f3a42640488095011e01fc7c38d9b244e362481c87a5152247cc8e88e131616492c867cadf04622b82709c7a50f5e012c7098221191645348ac827b02b21eea81cc73f0e82195c3cf92650aa23c143a8914125d612d489583b7219949c63db87b11e3e1c2494287af24e2480c2d58e5d24120afc162879d00fa012c32b90391ce149c63db87b11e3e1c243d18fcd0f7249c480b86571ce149c63db87a70f463f343d8927107560af4966910aa55b195c73852718f6e1e9c3d18fcd0f724aec3cf87b11e3e1c2438d87210cae39c493882c50db21e243c186b30d5a1dfc75d857d1fca3e0c29081e31ba6442c1af8de6a4e31edc3d387b10e421e8c7e687b925fe3c7c38486571ce23c2c95d879f0e36479c28f85191ba633ec67e857b0afa4afc919877f24e21e943ae8783255a433c36c80831e863ae47968eaf254d45e680f9130a3cf39cc1f091e701513f363d383a31b8f07bc885519983c6442a78fc7b70f4e1ec439489ff250a1ebc38d872b0e424bfc0c2818b17be4aec4a4879f1c6a2b043d68b0d057e3c7c88583ab07461ee470591991b8e16ac95e80a91b82349c7e687a525b6139426d84e90f3a4b646b9804b1ce236346e7831f26413f362d587b90e361c843af85ed0a9245cc61dc4db0b21371e52791b1057e309c5e88b390f5e301c3d18a691b8e30ec3d28a9123e647447e6899d22f2366c5fc9098a2f347d44e592391b4e25cc71190811c3627144ed90af1c0a45bc85589f5212a291c52f8edf213a422c5769175135227044eb89f12126290c52d8edd2136401c5748b051632389492992e1174a2df448b924b11fa02ac70780291c2e387c4d289bd13a627b47138a3f14ae42f485b8d9515ca2c0498a8b1525d22cc48608b5f22f242445d48dc316ba42fc5968b111b26422484690c3200238747658d751262031c4974fcd8f5e139426d90170f3a4b6478a8f5500fe012c11092272299479657d91791622424459691e4a497272c91c8da71c4626a44e089d713e2424c5218a5b1dba426c8038ae92102386c4e289db215e38148b790ab13ea42545238a5f1dbe42748458aed22ea245c04a8091011e23fc9748e0f24964c5261dca6923620afc5be87af23ea309c59c89732472272c48b8c071ec245ec5fc8e172132387c6cd8c3b133a3f344d292af043e3a4c4de88fd01563d540b5816313a635d44f189ed1d96389c70e9001211e295c85e8ddd16721ebc8fa8da71c4642044e289db22f6385c70f89ab1382275c4fb9095134a26f44e989f32126292452f8e1b215e37fc76f90a5215627b47138a4514b63b74850908b15da45d46ba8ecb1c3a40048478a57217a428c8038ae9160a2c64712925325c22e945e88b01262a2c549248b31187a430463a8b5f1e8e45e4122909115ea2ea457d8dc316222d7459690be98770afc4b984e509d21e744cd92af1ea93f368fa89cb2472369c4b98e232102309c4e289db1ec245ec70b8e1f135627044eb89f7212a4c8c4f890931492297c70d90af1bfe29a476f90a5215646c46038bf92132366c92992e1174a0afc5be8bd1122e26744d289bd13a627b47138a4514b63b74850908b15da45d495788fd015635d47398ecb1c3a3f348008b231642423c1318a57217a428c8038ae9160a2c647128c3b15fe2c5459890c116be45e48488ba91b862d7485f8b2d1622377457d4c3b95ee472c6b88d8325b235cc6ae851e987b369c7119081138a276c8bd8e171c3e26ac4e089d713ee42544f890931492297c70d90af1bfe3b7c85290ab134a26f44e989ed1c4e291452d8edd2142422c57691751aea3b2c70e9001211e295c85e90a3200e2ba45828b191c4a30f454791d12186423485a8d9515ca2c0458a8b3121822d7c8bc90911752370c5ae90bf165a2c4457d8d9320e638246b68c3b1c0530f685b8d9515ca2c0458a8b3121822d7c8bc90911752370c5ae90bf165a2c4457d8d9320e642246b6908d187a28d486152af8f460afc91c8917012a024404788ff25d24aba6e3ca690f46293c8d882bf16fa47d44e592391b4e25cc71190811c3627144ed90af17a2245c60380af0152371c04a808f005a23fc974879d1c1e139470b899d17f2387c4d492af213226944e087a51522366c4de89d723e647444e989f713e238144f69095212645bc7138a47148642ac51f8a5f14b6295c76f8edd217a427484d90b72116490a957c9cb1b4e388c8408e1b1352271c4ed90af1c1e385c70f89a51386275c4fb90951bfe29a43d191b116fa47d45e88c071ec235d45fc8ecb213238846cd89d313e6424c5248a5f1dbe42948558fcd063e087c749911102c606c40da89e3146a26cc4f68a431c3a389c52d9001211e3b748618a572142423485e908b216a428c921caed1b2a401c8ba8aeb15ca4c527e6ca690f46272c92f93231c3a27b48008e27148a423c52d8a571dba42f485090a32116) (ReplayFast.packedGroup 6 0x1c84613872716721ebc4ff82bf01ee03bc07c80fb158248143ce804b005a44fc89e91cb18533fe46149280a3971eb401687a10f5e012c3d291d123e62a445ef91b123ea2f4459c89ff057e2df4586879f12ea252460387a314d22fe48b2906921320c641a88d9b264213a40b1899d22b2492c0568dc100fe3abc8a04c299b1a13a4990513f8f5a1e7411087a100960c7c08e8f131d56452c89f827b02b230a43dd52058f4e44540c28ac10f5a47d454889cb129248e46d389751c46420470d8c27138a276c8578a4f0f4a474470291f313ea42545238a5f216642ac5ef91b125c20afc5be8b0d0f3e245c60384e508a22fe44ce92db213226a43d18a691b362704902924b1dbe275c47e909d13e2383c84590931c2e2bb45218e1f22ea296c4d28edd137a426c4e9900713da2ba47138a3f14ae42f485b8d9515ca472c18f905ca5671c9c59c87af0e361cac39087a10f5a0afc5be8b0d0f4e03e407b80ef01f62b041d182091c16487498084e925661e74025802d04423e7c08e810b02a2056c6b892211fa23aaa959d1f513fe272c91c8da712ea388c8408e1b184e27144ed90af149e474470287a123e627d484a8a4714be42cc855899d135227044eb89f12126290c52d90a7213a422c5769175260246c49298bd125c22e9448b8c0708a22fe482b92db213241443d18a691b3605449258edd1f6223f484d8b031c1e401c58c8e1715d2389470f8aff134a4aca95bd08f0f5a1ec438d872113fe1e8415f87a701f203dc07d92331b2241a483e92b7219647963d190098bda4abe2d585491ccd4ade3d39115030a1eb415f879f246644f43a8875f149e2f7c3938b390f5e1c6c3958721161a25d44a48e351582382c95b8f991b8215e42bf906b133a367c95780ac9b231d443af87270f5e1cac39087a1057e1e7c07c80fb0746082490e92b7220e3cac8a08db70f3a11042b99051005a04740858e6b1c8e1b4c6c89150a56f120c95b901f22bb39ac8ea874722b94c563db87a725763c7c84787b101f203ec98a90090f421eb439387af1d0e1c6c39082bf09ca44f47fc91e50f4546e618c91b8a0131e843cf87ad0e4e1ebc7438f2b057e48cc24192b70e8e41a480483490f4616ac9925009a0fa1d7c7d487511cd54c563d38f1f01f64aec3cf80f90f5a1edc3d887270f5e1e847438f2b262e423c38d8721057e0e8c10493150f4a481c90e84e508a206947eb8f4302b612146b88d8d1ae640243bb91e50f4616ac73450098e4e1ebc3bf875123ca39ac3d186d30e8e3e9a98ac79f1e561d7c9198483256e1d1c3a8901f25af39ac8ea915d9a523ea2847c7ad0f621c9c3d7872b0e421e8415f879f0f4e03e407d81ff040a4044847921d09d245743ce804b005a08847cf811d02164b5c3d2815b244235c47a48ca31d554b5e3af923303961d44834839325ad457638d87210f3e3cac228915d25b61dfc3d1875103de078c97d87a4a11f1eb439387af0f420afc3cf87a71d0e3cac84787a503c61e8c2d59324a11f40443af9233256e1d1c83483931f7945f618c83451e9145de0168d91a442373a902c7a503324812910c7a106320c7c91090dca3972c1458c8e2524a62e948e551e5a40e4c347b451cb96024c2458a8b2316422cc413190c11ae22d7c8e591e4a56f1b447ba8d1d203d4c4675d8ed11a3a161a6eece6b0db14a1e86881e3250d4c265d293089e3f3c7c3d087290f6140e63a792c4a4c70b8c9314dff8b563fe42b78e669ed31e9498b818d1ed149c60ad8fd6a54f089c74952ff82d227fa98bc33b262d3c7e3db87b10e421c6c78f870925fe480c96285ab0a36195c966c7b10f4e39c474590170f720e8c7e6910b23673c8c8d952ff8f6e1e9c3d887a31f9a4bfc1d582bd259a442a97fc7b70f4e1e8c7e687b925761e7c3d88f1f0e121c6c39086571ce2405c78587410e7e348497f82c50db21b443c487830d661ab425f877f1d761d447f292eb03c6155c885835f254e147c1ed90cd23e20edc8988cc722594a9e3d18dd309ea33f477191f1254d4bfe3db87a70f621c843d18fcd0f724bfc78f87090cae39c47859271202e38d47058a692576293c38d8c270e5227fc3959285030a062c5ef8ac11bfe39cc1f083e707b645ac055879d012602547c38d8920721e940f18ddd19f614342c84dff96fa49c452787b70f4e1ec439489ff13964aec4a492391b4e25cc71190811c361c8438d8c27138a276c85787a31f9a1ee497f8f1f0e12195c7389017133a26a44e089d713ee42546ff8f0b0f3e46c471a8e0b14d21cac5e8928516721ebc0c2818b17be2b0448b8c070a3e431c27a8cfb19fa279451b8bf913e2291c84c909314be366c5218edf2622296c85287a515223b7495b81e3213a426c84590071b222bbc8bb879d1c1a3d548be8091012a023c70b92e911fe387c6d489a51d9626f470e89d31da64004713908f2186295c84690bb216a42246ca8aeb15ce2c148b89315161600b4804517795222df432b8d21202e26745e88b390f5e25cc978845121e245dc8668b0b0802492c7aa8f58a2ef1ebc8bb8f55005a024404790099f0e402470951778cae404c7ac863308021b6435c90cca6231c2480b85191396252491c8da712e6388c84089c513b626744d489c113ae27dc84a8a4714be3b7c4f890931486296c76e90a11c3642bc6ff90a52116)) (q (ReplayFast.packedGroup 6 0x48cc97d8fe51d7a3df42a88f0a9b971e9c91c92670f6e445c88683a30f421ec439092191faa4aec3cf92850f5e0cfc6e5908f1b6e1e742289259247d4bee3dc875f24661d4497d52598f3a11443dc90110cae0f842728f591f7e338c30c8e6b25d61b6469e848d058a3df43d28f0b0f3a195c8f384dd1f7e440c30c9258a4331e843d3923924ce4aec3cf87b70f5a0c9401b82bf243203ec07780f725fa44543d887270e561ebc90e8107021e04443ce845120ae41446c887a52602056c0a88d711a3f3f449774d9187461ee46c89232a5fb1e9c10282bf064a451a90cc7b70f5a48e43d3926725764a1488b910d1faa0e8c90c87b920221ec438d87210f421ebc19f92e51b82499c3cf92fd03c61e8c2d58d2718c6347c88c854b1ca247a63bb9172a4331e9c9339117221a0e8c3dc90110f424a143d7833f0f5a00dc15f80ab18a24b946e087b11faa04346e5911f00864bf40aa921899b3336469191d4a6070e8c3dc50df8da620fc36a5239a64a1ca43d852b5a56a1482908d2110f453c7e8828cdb220d4c9699292bb0f3e1e9c78f80f9174a03ec91c89cb0f6e38d448b87a113fe437c3d886570e4e1c84395871b0da21b4c7ba87af16722f4461382c50d224c0c8268db723d21e74925820921021ee48379069219641f43d192030b564b142bf856f24ea3e62837c79f0efe34dc7968ebb1f323394970c589106a1632840d3250f6e1e9c3d087b10e123c7c07c86571ce2061410489172576272c91c80fb174a27fc3cf86d10da63dd45e88c27058a41348f4879d219e36dc52789491b4e25d471190811c3627144ed90af16fa1a445fc92e117be03dc0778e351582301c92991b1205641bc3c590170f0e3c2c3c48f011d763604705899d25b6155c96887a515223e6484c89a914d228dc8f98e6d19c612146cd89c11c0a41a482e89f511fe3834497915913ae45bc1a8834f212a383c6d4908502c627c48558a471c2e38544d393212126297c4de831f192e290c76f89d31616296c84e89ed1dba422c713909b15da28fc803917514ae2ba485e90b71b2a2b948d0924925d235b403f8df2a4971e9c3d087b10e4e1ebc867879f149e0b145be80f90d221c8438d8c270e562f4459c8bf90cae2f7c4ff80fb12ea03dc4a48ac1180e445490e90511cb60e8c08e810b133a1ee470591b1205641bc84c8d9b1e023aec3d28a91228247cc8e8815102ba056c6728ce31ae2347c6c685ab1ae61e8c534912d069e13dc8888ee324422c2c92551e98f3e293c4a48da712ea388c8408e1b138a276c8578b7d0d222fe43d886570e124b845ef8e3515821e9c60392f109ca3cac2028401133a34e46778e6d203e26a479688ff0f4a2a444e08ce5090a383c8f991d113ae3b9c4978e1713ea27c470285ab1aea387c84a90930f4629a476589a5148e290c865916f1c3a26f452f8a5b0f72382c855900113a63b7c76e92532362426486189ed213a426c6cd908d1c4e422c8039089147e2bb45748a57160a42f48b890b71b2a2b945808b1b1c4a467c7f787411ce14c0e3d38f1f01f24c9407d92bb0f3e1edc3d090df0f62195c3688691058a1b4c38d87210e124c0c1048e7123d21e7403e81171f361ee483490cb035641f43d1854f240616ac96291330b0239b47cc4f9b8f061cdc3c587890efe06ac9408f9b1fc947a607c80fb0f3e195c36886911eea1b4c1f08f2b1a72483c98e87a2a6071e9c78f80f9264a03ec95d879f0f6e1e8486f87b10cae1b4434887270f5e3dd438d872b0e42445484783a30f3a1ee4815906f26063cac82b901f241e47a4671905122321e9490387a302ba056c2748119240644b472250df8f3e1e9c07c80fb03fe081486f87b10cae1c84395871b26164874368879d09d20b147cf9311258a1ddc3d181ef03c607c43dc9299263d437e3d381ff01f203ec3d8872b2616437c3ce530b8f3e195c36886910e4e1ebc7ba86d30e561e847958d39203e48f43d2905703c6446498587a2a6231dfc8fe87a30b561e7c36886d31eea413469b93111b6e396a86fd0df211e36dc3d786510da21b4c89fd105220e336c69c8f2ca11f1e8402590dea64b4c9484751cb8f3e10242289104a64b1ca43d85315998a1ef2847c7a10f6e1eb415f92bb0f3e1e9c78f80f701de1ec439387210e561c6c3d7908f0f720e8c98a93250f4a07a48b3818523961e74025802d044244fc80e913d25660d241a287a3264213a47fc53258f6e1e9c3dc83a325763c7c3d887270f5e1c6c39587a1057e1e7c992913d1cce1e74025802d044240749598349068e0d143d18d9f09d243cc7498dbb229601fc6558d711ada449c6598c851eb54ace3dc83711c920c6418f8caa9ccf13948658d9f0f454b469688e66a03b1e7480e87a0995741ec6b88e71195619748a652b78b921622992c3a30e3603ec0ff81ef243a1e8c274913d1b3d4c563d387ad0f6e1ec439387af0f423a1c84787b907460afc98a85ab26494c563dc90cb0f45423e3db92bb1e3e1eb43d887270f5e1c6c39587210f420afc3cf87a701ee03bc4a48e35211e2f7c98a92b70f4a2a449599115030a481470591cb0f3a012c016913f227a39a461487a29cd30afc86551cb89ca114496d90cb0f4548163d087a70f6e4aec78f908f1c6a1e7c4a487ad0f622f7c98a92b70f4a2a449599115030a293c3958bd10e36) (ReplayFast.packedGroup 6 0x3d043d74f99a5563e6488592fd0f42061c03b92350f621edc39387210e361ebc0278f271e5244f428d905f1ae635746ab8f17251e39c2794ce73251a02a474382bd058a1eb42608f289f334bf43d0818700ee48d43d892ab249a07bc3dc8f990f6e37647fb8d770a32417c2748d4f1e1606ac8d7818f25121eba6bbce73251a02cc6bb879c9f33493497e87a100ee1ec47cc84e90356392c916816525393e6697e92ab0f6248d40f7924d030e3fdc290872125c535de0d68d76a46b1ec439485b924693fde83287451f7a443a91ac7a1255648d42da910aa46b1ec439387af009e01dc97e8187040649340f1923505e23fda91ac7b700ee48d43bf4e999cca3a6293acadf04522b82934c1211d854afe290851b241213a495f53018b7616cc6ed90d10f454afe3ce8047257d3fde2b69074a403022c7a94c33a49a376a837d28d0f394a4e3db90650e064a4c8a34c43815202cc63c8c431ad94aae97e92672555420632b92eaa5574aac97e87b1040242046a487010f6e0e9c1d58f1907461e843dc87270e361ebc6b985b9202a41bc26d9294a02b013c1ef9015257d41be3d187011a921c6c6b987a10e4e1d2c395906f1c9601dc6c187af009e1edc38487ad262e3a340d584db0f4a063c291875f0a62499467e858524624a746198221240141be3d18d830f5e013c3db87090f5a4c5c83284e9022e148c3ce84f719fa41bc36c86d10d5a1acc25d8ff72026088c980808700e2068c9348de6a6031e8c3d78f2721fa30cc0c7930098671ebc17687b720ca4a249348c33222141be3ce87af0f6e1a6c346869310664444369902b06a239ac7fb8d812512404c1119269010e476a840d081074e1eda840c7b7074642043dc50778e521e8439387af009e480c2d9851b1e7a4afa840c7b10e521e8439387af009e1c6c39092ab0e5642046b98f0b1b1a39c432b87ad0b723cf483b85190f6e4c5c99087a50b064992840c7b10e521e8439387af009e4aac8408f3d20be4afe1f490770f5942062dc92aaa4d31ebc1a8834f1ada4a246b8825d1eb5498635f8fa8a0ef0f7c83b5301987e3ae26e5c7471b95440661f8f52a0ef1e7404290f187d60f7c960c79d25ab088487952bd9ba6148290aceb124294a7e17082ef1ad94aae03b92fd0f621cac10687290e4e1c6c93387a10f5e0614027818b25561edc1d383ab074648e43dc929f01524af496a870925b21eb474b92030a164b043d1529f8f621ca43d08077057e1eb432b8709246a4a7a955d2fd0f621ca43d0818b0e4e1ebc027818524ce1c6c03b872b041a1edc1d383ab07460b1491c87b9015e02a495e92d50e124b643d68e9724061e8c6ec808b25124aaa96ac7b10e4e1ebc39487a1009e1c6c390872b25a94af63d887b900ee02a473992390e4e1ebc39487a1009e1c6c390872b25aa1c2428887ad2582410c3d152c180ee02a473980af0f5e022c96052d580ee02a473980af25aa4af43d152d58f5e01dc3d88dd901164a2479380e325aa32547388d2121aa1d0439f8f0b21ee08ac116879d21e2137483b9013104e440297ed2fd260249843d84d91898e1b42930c72b221a086c394872125ea49843ce85bb07be3642808c3e90f594c063d892f52601469639b8fb4a6031ec439487a10f624bf483c84e9022e1e741ef87b707464c048d287a3240616cc29151a58f721e8483c81170f3a0f7c39387af009e046408484e90e361c848d29011222e176c2f185bb0f4a148c95d8dd31ae20d3c8f051a58eee1ee439587a10e4e1ebc027905120f2045c3ce83df023213a438d8721234a16e47288fbd1b224a549348522a6031edc3d883a30f720e9c1d587a125fa41e408b879d07be13a438d930121024afc94a87a2a103404488b877f098e1e1428c874b0da54afe95f9117098e1842925c931092624ba728c7450a314c062dc92fc99cf338c6738ebca5eb1ca497a52fda5fa1ca43d852d38f6e41fc1588f48a5fb4bf43d0810d20f21ec297ac7a1021a41e293ec5210a323994739927d0f454bf697e87290f6144f638492932279364638d907909d2364297ec7b725fa01dc97a92d304361ec439587210e3641e493084e90f3a4a346c8d2950a464b8c3d152d38f421edc03b83a30f621cac393871b20f249843d784e90f3a013c94692950a321e8c83287450e1237643d69215057e444404592a320fa038c8ed8f1b25a54bd62da92fca34b06340c887a50ebe4692971d24d0e364a1a926cf7f24994bf603b910d25fa1edc1d392e325e94bf678c910d00ee1e843db83a724723ff491a877ea4b30f848754fe584461eb2631d0650a313dee1788f7a9b971e1c36c523b869e379a90ec5530b193f5632586b70db14a1615f900ea43334bc76752e786424b9a95dc7a1066e056c82852399e321e9c91c926725761e7c3db87a124324a1407d80f921be3f543d886570e5648743688f75209a48ec089810702220b143488db7093a34e47808d6f20a21e94672815b0b2235c418d8fd90b561e8a7eac7a7250a03ec95d879f24721e84933810d243a1ec2942c7a72472499c95d879f0f6e4a1488b910d1faa1ebc1d187b11b961ee480892fb03c6318c3d14eed82264b7c7764c638e361c843d0833f24ce16ac63191191b923bb43ce87771dce152c8b94c638b561c843dc804b0f3a11446938c62a5f71c843dc87a50ebe))) (q (q (ReplayFast.packedGroup 6 0x1edc15e90c8a69b4d243d1534b8f6e0c948a35349869241a29a3c7b707564ca2957d2af0f454cd60fa93349df31e7422883e11df14d169a287a69d0b1ac474253458b6a38e29a1c4512683102c882533f821e1e727f8d0cf1fe21eba99ec4b9088e441299dcd4f1a9a3efa99cc79f0976441299bcd651ae544de3dc8f7f1c8539be15c87aca54b4a943cf4c79815231e40594d359a6a39bc89b53358692392266ecb0b187a42e27d6c7a31f5a44ca880cc472201336e66d8cdca66735548775331817636e2719ce33212e2d74718d0bf1c624b24593532f822a048c290532d99f635ca995c7a50ebe44ea8ecc79f09724762994c7b7057a451a993cc3f1ad936fe6aa8d591f6934d689a8d35226d49060c3910c9ceb1e7c2609104a047435475480aa9d671eb432e8eb30caa408a615ce73015531de8a38c77221d3cfe22084c123a9402e04880930116023c3d792892016011c79f90d49e671ca43d84df5926224bc7b08eaf0f49400e5d3900317b5385647e808d11fd387e70f8e14a48f39cc0545269845e49a2875d0eb248e381e118879ca4872a442e58a8ea123279429589e2a12f2d7c84b8dc3212147d68fa8af698eb11246b751f58c5a2bd28bcc6ad0d661e7c91e9178a19f433c8fa879c9c2701cc6b6509197524242614c4c1223939a63dc875f249d41860159060a40b130436851d1946a28dc8e885550f4932162a8858e99571e8c89b883d2265367e1a7910ea0434b748108f7ca2871d447d651b5a36a431c6ad91429ccf0ae480752b39d4626ca98fc7a50a923932988c7b705520d1c7a44f77890612347bb530b85d23c9a722c5d90bb6388a7cdd0cb0f7137ce32e87b09c471ee486587a2a15f17642ed8e9b8f460d243dc4fcf866a3f3a978c4450f3d3b6676c879f247a44128cfc02d1f214c063af8e809953446c65491189b233644980919ea6134c046c89308a343364498091a0a64b4c949788e9a9db74bc49928eda9fff4c949788ffe9c37386c85750b19c3642c26bad2f11ae9383e9788e0e9f734bc47dc4fdfa5e23f7a6d4d2f11b5138869928e20a10b4bc48424da79b4e388a8bdd2f122f5425e98090969c3b4c9470e50919b224242801cd912005370e9808dc2a00b4c048024ecda64a4bc47664e09a5e24c947044e15a64a2692916d325135136d66da89c6995332a462c8d709aef493473292870f453fde83e8fb6a51f16ac2a48ee6a53f1ca439591189cc33dfc3dc85e30bb61e8c73087a49bbf39946e98dde9e2f39ac6b7876b1d01398e73187a29ebb3c2c3d852598f5a185492c52359ce600ac28d52ad888e16b42c6529d8bea176c88e520b8f3e407c8a050ff8f3e43fc905929c9aaf1e840258dc8a57f19543d84f69808e0bc47934c33a49a1842794d0d50159491e3d683e1248d41be8ea87b8a1c311442728592a38b1e948a7883b22a1376e6db84112231405608381111ae1368e30990d29c5f42b471792c91b45384662a8d709b6745046d8ce6d0da943960ca90e50f49386e6da8e1b139636c44d988031369369e9788da7129625246d98e10a5932cdc9648b38a6032df498087ad231e2dfa980cb7d0d322dfa6c8c7b10e562f426dacdb5264b266c274899ca5e321fc97887ad07da21f2978c87f007221f26d8c9c51b6138468bd8e10a3eb47d497887aca0ef0adc8655323a3e64c8c3d252cd9e1639c297ec3e11f7d4aae2ed86109f331ec43948f990f461ec495592fd0f42061c9668d610e4e3ff43bd92030f5e41dc83287090e964b6488791470f6e1eb483e82c105724c946c89301202a376c291924d23894c963d0932500ee3a1c15f85af09ba438283bd2fd0f42061c7cc87a30f624b34901877b1ffa013c83b87b7264a01dc2d7906f2412146c72e879d1ce63ca41588fab016637bc6209288a59b1ec495592cd20ca1c248a387b7057e1eb2966d2fd0f42061c7cc87a30f621edc83b87a30b5601dc39387210e36480c3d78ff909ca146c2c18e870efe1eb47bd86571e524b32837c4e9022e41bc6564f998f621ca47cc8d610f624aac3d087271ffa43443d7910b0f6e30cc83287450e124b6488787ad1b0641f41a783491e363da2619d2ab0f623e646b087a125fa061c39587210e4e1ebc868910b0f6e013c6199301202a4afc79e905f1ae636346ad8d571ce2195c3d6931726421e9478d8349219648c6406910e98671ebc02790d12216061c0c581851bb201dc6199231255a3c9c15b8f29015e41a428c81b109d206aa918c07725120b7c176818f24fa13a40d54c33a1a216d488552ad8f5e485479387ad1e52146c82f8d731aae4ab2900c18f24013e663d887291f321ec495587b718661e847cc9231010a1e7497e818707be48d42728518a4631ec43948f990f624aac3db9231186741943a287090e96451c88787ad20fa0d2415c82c11f6a36446195231a4624bf43d081871f3248d43d887270f5e0bc480a877f0b061462918c7b71f321ec4955923120ca1d14384874b221e451c3d6907d05820ae478e8d91221548c63d087b10e561c9c3d7804f253a4bf40c38f99202a1c6c39092351e7a4afc82f85191d1a06ac7258d7309ca1e949188d570f3a391c7388f6f1eb93e663d8872900ee48d43d892ab25fa1e840c38f991e2e39cc3db8dd9227a146427481ab0b06063c94f877e9e2f02cc049808b2512) (ReplayFast.packedGroup 6 0x3b9634c8ee4a36707bc8d9528b9b8211d494551d38152474c0554c698f6e0afc634512d818a4c9a6bfd06b0151465e8cb92c0a4ab19543684d678f46078c88b4d699ad2359c89d4eb18f4a49748924c898f463ae44028f089ad735ac8aa4ea38f46379c7c48ea30a413f566b29108a4d34d7407c8e38a11f423c3d74f7f83ee3dfc3d185f90f7145e601580a89c7703c471d4ddf9b6e013c025879f243639d2978cdb7009e4bc488252c389721842634c7b7064a3d228fdc7b91c1646c48fd5181a30207f2637cc6f18d239cc993511f9f3a06aa728c1871c713d4e1a48fe89f5f395488d4c73a2b632c47a14e619cc2130463951e19fae32548ad4ca18bc61e8c3db834f222232848f050439fb235c27d2cb0d187a2c2a639cc731cc23e947a085850b0615d42be87510e9e1edc3d383a70f620eac25d83a30f5e4d7491c8ffd26c21ca43d0904325f63ebc7a9879d1ca2061c086911e9ca31c6c94685231ca2480c6bb8dd31f7a4b0c3d14f539ea61e827d7c7b70f4e0e8c1d587b1074e12ec91c92fb0e524d849ae81a9223e499c7d7511fa22e072488f4faf8f6e0eac77d879d07461ec41d38ffd25f61c6c39493610f724d741008faf0932377c241901f22f239a469492f6a0871edc3d387b1074e0eac25d92391ffa1ca43d0871b26c212fc1d187b90f5e4d74926911724ce06140c590430f4a17b42f887a324d239cc7ea8efb010601bc3ce83d707c21eb415f90231856322404780911d6248fc92a8d7f1e0949a63d287b70a461464728906525b21c2467987ad0d6e0afc7b191109fab1e943d0928d1ce61e7474380a9022e012c3d6836322960f6c34c8fd524d2391c7829150a087499c92687290f421c6c9b087b726ba3ebc24c85c51bbe410c946879d1ea7045c0258f52a087148c28c904325b21e8c67e8e8d022e440a6efc7a1034e06a477d80830f3a49748ad81651bbe148c28c910319fa4b626efc7a10f6e0f8473987ad262e0afc99083192222328c9774faf8e521e8438d93610f6e44c491f8faf034e06a477d914b0f3a05746ef83bb07c21eb498b82bf2642363418c8d73222244b41a79193a4061e8a7d7c7a126c23ebc7a9c1ab03a2452a7d7c1a5022e1e749468ddf8a46146498e8e511ba6377c96c87a31d723d8c67e8095225639aa639d35d18e63e643d34c7389823982951c351055a4442730c7b10afa160c7a08fa50f3e1ebc9ae87771f3237c43d38e6100ee1edc3cf87290f42013c9ae90fd1e4e131c95180af06be0ac46398faf25123f6c6238f52a5470bb416f93271ce630fc951928925ea05248c94fa59f4a1e7c9ae92a51f321e9a639c79f017603149448d6d18e63c9a952c7b1254a3e942c285830afa318c28c879f26ba1edc03b928d0f3a41c47d587a098c7318c7d2879f1e821ebc9ae87b706360c8403b84c720e243f43d0804f021a3c9c0d582df05da32a40a4932698c73d043d78fa50f6e15f48878c770f3e4d7483887a1009e3ebc3d290af1f3237c2952d13d0f6d3ebe3cf8faf25120bb403892a49f4b1edc3d8913d0f6e3e948a382bf0f5a1ec432b935d18c6130477a87b90aea15f43d38efd03c631c4887907d226a3fa466087a3097e12d42c18e710e6643346a58ff9218e4dcc88484030f413e968328c6309821e9c77e81e30f4636f42c18d4b0eee3e946af92671ff13e967d2934f8d8a39c2631cc6309821e9a631c7b70b0615d46388d4b0eee44ec6b28dbd1dfa1ec463181ef0f46499c9a5d13d1ff1318e6388c630f621df497d4c6398c641949944c639e821ebc3a887a50f6e31c42ba87771d7a120c89d8d651a9616142c1857d1fee0af463187ad26964d3c8648e6898c71edc15e8fb7268e1ec49b0872918e24d746318d570f6e0af475e8ce922761e949ae8d0319ae12f425b8e71221a442c863814926b23c8a681c7b122763af46b284991eb233fc6b9936f1a0644d486491a50f7131c69ae86091ed74934885503d8f4a1d9481e4fab822e4d743db84c1098e3b847d58f65191606ac623937720ca451c63b8f6aa6ef322c922937718e202a29bec7b7055246529bdc3470f71318e8a391e718c530de3d682bf22214de67398c2b26f230dc0544e138112384a9bcce73185602a46419052a6ef49149935375868e41a29b9c7a701f6490283fd07f056241a29b8ce6d1d014dae9b587a2a6df1ce43268e70a6db02a4059808b1d4d4dae2308fe8a6d33fe43d15367992243e29b2c2b501060bac8ed4dc7873e371a878d0f10f594d8e19e87aea64f02cc63c9326a6c31cac3d84ea99ef23aa2922c02b1ce61462679ccf3248936d66da89dca45b36d44ed4da79b4e48b29afc19b031a16229aec0f30f3e130c07d87a6a61f012c9874f3f88ae3cfa78bcf170f714b3e967879ea50f49349435321a6421e829aad3550f613bb60868eeca3c3178c8f05335a66a1ee29a1d3430f3d4cf699e879e9deb3bd43d34f699ed21e7a8f3c3e923cd494603b9250a0d700dc835528d87be4a328bed17d0f6d4a1694287b6a3c716648f14e4b8e52392a87ed0fd0f3d4676274919ca33713a48cd51afa35e1ec2954d2a90f394d6e7f08fd6a6b306cc05553578aa216228dbc723236d4d56391871d1e164b648d753538ebe3af266ecb11162633745865351857a1eda9a7c7a3255e3fe483e9065222544de2ed9136a193)) (q (ReplayFast.packedGroup 6 0x47744f1522d8f5a2c2c7f7922ca743131c71c526da726389c6ca939524d9386e4989331125d48b658a922ca19343246c98fa5162e386a9cfce2727294e6e8038d9527124e6a642c4db19094e766ca9392a7374e4c84b4eefa1a207a47775399a00a24ba9cbced31c4e4e5452b90bd2146401c9c4909727263654702d0b7216a2a3c84691f3264b40048614d919646425a70fc349221d399e73387b699bb41f43db923119d243ba69bc1ef0f4634e469b4ef1a0fa3d2a69bcd371de13fc67f88cdca4eb49d470f50c99fe243246c85309a1924c228e8d1d124ea4c9276dd2751db53ffe93a8ffea10b49d48424ecba4ea3b2a84fcff1213d42e67f890b89b273fc46c94ecda4ea47447664e09a3a249d470450ab9fe242aa861d1d1218542c685891d11c0930be8e890b1185d4e568e88a3ea7273fc45725391a1922d6a6dacdb513e9369e6d389c2a71f36d44fb538da3a2290a9c5d1d1148d4e267f88ae8a70f3fc45765385a1922d729c1d0c916bd4e066d389c0a3f72f7c8fd4f4f962a2bec70dcb311c3548c69189068a00b24c48e69004a63b34dc98e4c458f3a31147a752b98da63dd469b8d6ea6b342bc72a87a4a17f39ac61684710db146863dc85ed0eae3a02829c06f20a5425e8648b0516022c6c59790c11b8a425c8d08b5d1f4a42fa63ec3491bcd4dfe9ae84c7264e43f28c3d1870e613ece65192ee9c9f1c9472752b3a56626d2916cafb1c372c44719d0c91c65433e3d0804f20a136e626086109c5f1e9c0c39116a31b46347174e33965a38ca701cda91aea380c498892f1bea31146dc879ea5df4bbc3d650b19b6a42c486787a51c3642444ff50cf9b6a42c470d91f313f936d66d38db51382433c3d1922d189e272a867cda71b6a3f1c4e04ff19fe21eb48678fb30f5d42c64fa90b0a34b13a4990531584fa0a143dd4cd58f42012c72d4da79b4e49d64ba935d12e53ece7d992750f393ede87a8c451ad94ab62a492ac9d5740746b851efa3de1e7271bd35d23a93f463d6822106323f4471b8eab04f600943dd4ea7888e161a9a9c7a50bda4d4a98ecd2f1add40a626d90289df31e742728ef89f871e942a4901f1d7931ee2a58caa9cf703d41748e7aa0072e647428b9aa00b12543d24c3d960a2c6458d8b0b187a2bfa6e1cdc3200a2ea4801537da406146a8c4d189083530ce19d8e549cbf1c242708e5ea6a31c9c3d84e078c3a381a748cfa30f5943265ac8df316ad3d9e3db8f670b561e8c2da83ab21921b1c07c910b249a43447be87470f613d9e86486c71ece1edc1d582bd1d21447e2908cfb0b213a46834907d0eee3ea43a387b09ecf1ec47b38e91223e195c32a87af0e961eb415d80f920d637443ce84e526a2161a7b3ce912192447c36386cf01f241943db83ab1ece1eb418c831f0f6219543d78c3320d603e43d8937d18f6442c9268fc326a2161a7e1c7a10f621ee427484e5202e1e747be804b26c21d7c838d3210f4931ee83580f926fa1e846ef8c7b1b824d442748829258130ce8868c3304354df66f284e120d64d427b3c6570f613a467488f6726f93a4674887ad0cae1ec2748d11f01f23a4436782bb006e41c43d08de51f861e746e787b0a0e3061c07c9071043649343084e9187561eda7b3c3250f6d3f0e6e0844b1f8536ee83e8f48a6a3370428c935108ea02a29a3c32526f943263d883a52192195c94287aca1931ec41d287b7057a43249a487a2a1930e943db82bd20d203e41d287b7057a197432a87af24a2195c3d690c9068e4d1c832906b1b76480c2904dbb89d21394270879d0f42088402592c11b763d9a864c3a50b5643243d1511fa23e1eda66bc62b1ae5494616d82f30605447e07c911f24a21b3c66b9267221a086c748924d191a1e8a66bc2bd223e335c07c87b10cae19543d687af0e521c6c3d08e870e424a34865931d0f45447e3639251223e3a9c83e8fb69d4f45143a387b0a23f494407c924d04361ee4926925101f2442c2ed87a50c0e178c88f8ea709d21edc15e86c719aa1dec9b08f410f5e0b9c1c5837b262a3ea47b18ce906e2326475153158e8e1ec266ac7b9249a494407c910b0bb61e9430385e70bd2447c75384e919aa3d7c7eb81630f421ca43d84cd58f6e0af492886c70d9e03e43bf92a51fee16147cc92670a4214647d491052282335465c8d0d26293a9e7ce910aa23f03e466b92510f72493488f910a994b1e8c5918b2124f6096c1328d711fda32929becd030f614c063dc85ed260149461d587b699af335c1d587b699af01bc0418cd71ada49449be87a2a4a31b3c03b879f24a23704882807d0f3a102c3d787b10c9e100466987a100de335c75380831ada46949bf8c7d05ce1d2c9ac87b7068e41a29acc6cf24a21e848d2807d0f3a4d647fe923907be16cc95c537f8b5e32342f085e31f8a1ee490490652621469607c9071030e086c9268c8d8b5e184263ec08300de335c75380f90cba0c0c6b68c7d20d1335e03b879f00fa1e746e086cf01f2335c8828db708161ebc3d882db0cae19743d682bb060632349b090f8a6b31b1c3a38fa699af0eac3db536388164d8c3d04d038cae1eb2674d07d20ca443a73cc79f1b8239e29b9c2b505da476a7d5cd610efd41c63d381871d1d318e7308610a17f2bec85f8b17165546de3d8865321de35748db52a5a0ca451a8ccd1990f4d) (ReplayFast.packedGroup 6 0x1ec49a2849f0f4e16d471d903118f2370438d87270f5e377c9dd90fd1e4e1e8c05c8fe324064a2477487ad25ca376483292d91d2e3eda774c7b90f6e1ec439387af07464d1424f87a70b6a38ec6e09031103e31e46ef8f2705da43f47f180c127761e8c38d8df11dd23dec8cb937f0296478a8cbc70920c64df27bdce3b0f621e9c3db8dc10afe40e47bd91969dd31ca43d84c798f621ca43d04fb79f6e02c2945ce551ae20dfc7eb52b19ce602a26ecc72724061ebc29092090a3613a43ce8e73008e4b02818d0310f614b5601692d4a0631ee481887a707461eda818d0311bb21ee42da8ee51b8238ec3db83a3103e38e436580a91ce641548329110a0ab39c482f851b1abe1c8482a4dd98f7237643d383a30f6d37666ec87290f41376681887a50f6e1ee41d0881f074616d471d8df11c723e042ec849f0f46376461b87a51c763704958874f0afe15cc28c85211ce64a3494580a918f202cc3ce87ad056e022c77493510cae35b43d787771ce20b7c86390fb225a4542958ce3b0e4e32143d792b1009e02a463c80b3057e0adc04587ad1ada195c6d78e010e42448c7384dd98f46376490091daa56339cc28c906b0a36139c3d686570e36386e82a8e70986f41943848c36a40348043d151db9b821c9c3d79361009e4a2479380e3093e3e8c90287ad1be60afc8ed90f9192649da818d03126ba03c49a250319b8240c477280a90296051483c50318f4a1ee46e087b707464b941d0881f0f4e1eb438493510cae1ebc9b087290e421c6c9028e710f42013c81885b51be23e042ec87a31c3635546b98d83190a136c2a88d230eee1b6469692b10f3a45e4015810f1ef20ac415b83631ada4c1c8d68daf20f54ac66e08443251a35bc2928d3925614f2e3d190fd1e4e440494482ed05be4f2615892769c371eb48778e7307c24cfc73d50318e521e8402792f5029643f47938c79206202ca925d24b1c354f1e34691d4a78b1a5c7d153c38dfe39c270bce1724e94f066aa93bfa242209487753bda492425a9bdccb31ae13f467ce87b8a2473bcc8914fb799024bba83dd07b2245387e6ac8af6988b42f4889c9ed273e295a70ac8fd11fe025c70a527186f649c273dc7ad21de39ec89051e38f421c9c3d7804f0e361c8495d907925ea13a408890150b1e36346b9854b0f463e241a791e29c6f1e8418d83211f5f40547d75031987e4a2285fcdc109d220a48f74e7b904a381c87953bb9e4e0bb416f8f651fc649da7bdcdf10bb21e9471c849f1b824e4c66c8fe301520524888519799b23f8c0549111028641e266cd0fd0e4e1eba92dc7b9228b39ac8a2519186a24642726c49f263d45163dc8f7d228a1d743ab8d6ea63f110422b8d879cd6437a99ac7b907024cd27f1c2b1056e3e3270ac8fd11fe49bc70a8fe2a6334c646c09002a6173b2c9855325a64a4222985d0891c3a4c96992908c9ed349d470b8e1912964ebe7b08d74a76f3b2c70e53938f6e4e4c9db844b088e4ebc3d78dc10f3a03c47b45393a76e03c42258447275e4edc9c987b91b821ebc3ce804726163c9c6c390fca7274edc0788dc1089e111c41793af0f5e4e4c9db87b103d21e940f787a30a92493487e931f240634d26c3d3af0f5e0bb49c993b7249a113c21e8d870f4a1d7c93285731d7a393492d4d87a75e1ebc176843d089e39ac9db9393105e078c0618f8d1b0e35bc3ae912f0efe358c2b9874f1aee32ac231846519b1496e92d9330a76f4e4c3d38f81105e37c275bc22b1d6d4c763bf931d0da94d6e9ad87a4a61703d49855393a7264edc8cb93af0f5e1e846e0844701e23dea8cbd393276e1e843d8919727760e8c3dc9361275e1ebc73d844b0f3a011c417844f087a370485f86570e961eb48188e3722261464274857f188a1dfc944875d24b5444e239846f23a938de9d787af1cf6112c3ce8047105e111c227843d1b823d9471b820908e641b428c4e379c6e3d929ddd39301e237049c993b70f424ebc3d78e7b08961e743d891972776011c2238f27222643f27cdd3b90b1d444e38d8721275e1ebc17682df08961e743d682211cf6011c227843d1b82444c3d28f9b09d215fc622877f25121d9492d4f9b8e361c84417844f087a3e6c832874b217e1ee470f87a3252a11cc23786d09f37112c3ce882f1b823e6c28c82ad00663eda889d36108961e749d787af0f5a088473d844f087a02f47c680b7055a444c7cd84e920da4114749818b030a3f4472a5113a0ca1d2c88990bf26f53e6e417844f087a14647fc847308de1e8c8ea8f9aa7771a5c078910b098e3e8a8cbd3af0f5e1e8473d844b0f3a1ec4023844f087a370408791970f5a195c9dd83a3217e1ee29ddc7a1030e03c410d53b98a32148c67d92d8a76f1ca43d853b58eba1dfa8fdd1fb0f614ece26392aaa763428c80353a1a7421e9a760cec10f4d4e4e3d3882f098e38e2713d0b122f6385c93a8da713ae4e3c84a938b14be42cc8558b0522e235d47658e2113a638747698e27272a295c85e90b71b2a4e4c580909716362c8c590900504b642249d3908d1db6430a9d7c7270f614ea68008d9521864e4c8468b0121124ea29d6d39316024ea29d5cd9527262c0480253a9963640129d3c79d1c1a3684006800f0f7540166c98b171fe238ce5988dc51c65386e4978e1b200a496a9d2d09b200f401c9c453a393ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335c6b74f738f4a1eb47d186d90c0a3dcc3bb856b1d793dce38d87ad0e42495c7b991210dfe419c9ab8d729ee71c6c6968d6f1ee6419c6aa93c2a3831c9c3d7932705be31dc94453278b6a13941f091da98ef0ac48348c7721fa474a93ec2b101260d440558f4921fb05240a1907898631e843d68c3121fa1eda92cc7ad0e12013c02287af24b21e7287ec7ad0e1216d4393871b0e421ebc02790fd24fa3c9c98382bd0cae418c82a527d8f5a1c2432b82df05da49f499384db1ce635cc8e0851a986330c43db87a126c241e439387210f5e013c86790fd25a63c9c98382bd0152050c99452d38222322c1769327028604e496992891f1a4cc461f8c470f4a3b247239155229e15243af8c8898631edc3d08c3120fe44b49838cd90ea220043938e4b0eee1ebc0b28fdb1e4d44b615e9329029202a27edc2e90cae0b7c17692890db24c9c7c693311b0230fc623813d1fb639ac644cc890f7130c63d087b71002060c0c4818726c21c9c72587af02ca43f4618912d1e4e4c1c15e916d015e313498a87bb21f2318418153078cae4812896c2f105be0bb49938149027a4b4c9448f8d187e311c3d28ec924ca37c43dc85a9191143f687e912d0cae481289bd0af226d3de67f087a49c871ac43568e4303ea1ee290ed06b015139e673c921ca2f315242c64ea59d4a1ee274cc5b31d32470a79dc5bb1e75476e3848518a247451c64f9068a4b3194c92c4e6f8e1239bc9c651e38636478a700c7270f5d38d66aa8e7a9ef7422c7bd4ec19d821ee28fdd1fb1c693f767ee8e349c17382c71a512d85d2013c07150fb93e24e3a9bac2b126e943ae87587aea18f1ca43d8507fa0fe1eda7f8d2d50f5d421e3d384c122a53fee7fd9086a71738e4308924d2715364e6c98ff0a017272c4f68ed320164acc9db51e39caa392a9bfcf0b0eb63ed2679c27f060549d698b8d70a71b41948a353cba6ba13049e580a8a71703c410d518ba316106a8e1d2d923854bce18f91469fa707a47bf8fd325e61ee28b6c0270151384683e923098e71e941a8834f1f1a31cc708915aa31f463c8b653899ece1b6a96ad2d50f394e1e832910e9c5b04dc6f34db59b6a38b29c7d38f1c5942566da90949c3b4e3c84a4da79b4e2762710cda713ad4e069c089d69d973b2c7105085a10a38726cccd99270d365e6cb93889c5b38b49c55095a12a4e2a715ce2b2719424e849938c9c33386493a4cfb99f633ca8dbd1b70f59465e7d187b0a0ab41543d8528ba5161e92987d30f0f414b8e39092e29e9f3d3c3d352a3a5461eda631c57d18c539e62208e78a6df1bfc9b74dc79b8e1e9a83bd0770f6d44fe360913e9b5f37cc32f4c6fa6c21cba66dccdb0f4948c691887b6987330e4637537380f24dca805c9e502c2278a7a7c5d91be141ce3d68b0d20e63d3a9c8ca5713a64e427dbc68d0d2635ba98fc71b25b14e5638284eb0a3130f658c8c3d161938a671493949d2f130471c4ff39cd63fca827ce6d1a72413c8994dc3a5124e0e64a80e2a18343049c1508ba1164e1a9d6c7b706364eb2964c325222132a688c8339195137165808afb16062c6c58a8e33962238ca841d0830f394e1693d9096a31b16b4816523b8d2e12ec7d14e838b623a0a7c4c7a31f1248ec6b84e31965a38c48c693849fbf31cc6b84e838bc61842682c6b90d6e1ef46828e829b4b4edc8004fb99f7236947ef5031a0624e1a6bdc0931af5495e34892569c4b38946e292c9165d4ef63d78b39277949be9378d6f11fa118447f539193da4e7a856cd931fe22c5c5968b271c6242b49c2d3852722370a9ddc7890da53c8688f8f0a9d4b1e9c2d48ea4a75b0d348884d95960a36548b893aca7871ec432b93c29a471e8439487b09fc73f8c7b24d25a72634927bdd175272d4f2689d90e320414ea63d28a8f274642dc9d45031a13a422a622cc45216d34963db8d25074e40c42da92391ffa15e43bf50318f6e34943d883ab074e03c481893c924723ff47bd849f0e521c9c3bf93610f5e348c22884410afe1e7461691d51aae1d2c7904f7ba0623dec69287b7074e4f2478c87a11b8203c43db87b1279602a49dd87a32472370407887b10e4e1ebc87e81cd222e061c74b53bb8f6203c46e093baa7931edc69283ab01e240c49e4849f1b82114498f8f3f1f6e1e729e4c7b71a4a1ec410680f120623dec6e093c90f464f2c054900b028a41e2805cdc101e21edc3d893cb1d2e02a29e5cfe319b13a5e3d892910e123a5c3d653c99ef61edc69287b101e237049dd530b9aea4c2a692cd2526ba4d12692c7a70b6a40c469287a30bc637c2692cdc10f6e34947bd93bb0f61319663293c89a4b127c9a24f139ce60f8478953bb8e4e1ca43d787a1009e4eea790cf210a31336e05e815922b53ede77287ad005a02a2790cee51e413dee3d290311b821d7c3db8f7b01e20e9c1d583a30f621dfc3938d230f5e15cc7db8cdb25f63af473590fd092a4bdc6928d6e9f6f1edc7bd83a70f4a40c43af8dc11f6e03c41d5877f1f3215cc2bc87b10e4e1ebc02793611a4617d42f685db0f4648e488b818b030a4f2c24f8ee7088230b48ea879d1be63b948058f54a7971e8c79393cb1b5e0bb41af92769ef71e9481887a70bb61e9c2da8df09f6f1e8439487b09dd34d543d74c798e120f846564e978e36480c6ec8e9725b140c63dc87b70746) (ReplayFast.packedGroup 6 0x4aec83187ad1d461e840278d7926e61edc15f87a52576349488892a3069e3e3496792ab18663e0c9648c731936336c8ad879d0232054438d8ee7277230ac789827b1fd9418e32b870920aa1b448c79062a64f1ca43d093b31d2a34b478d8d250ea21d3c2608e61264e1eb47f087b918da37c410692211a4e40a492d93550a9a1ebc2c8804f09d213943ce807525a948863d087a50f6e1e8c39387af009e4dcc9678d7b254606649104c6d9fc21ee499387ad09821ca43d093b30f4a3a543db85e30f461c9c3d7804f26e64b3c6358c6d06a2408c61b906a9fc31edc74a93270f5a0afc73087290f424ecc3d28d2d1e363494958881f1be230dc888906b06320c7c0548e5500d601e403a879d241213942c88fe10b2e478493552cfa59e3e340358f64a64f4ecc3d28e950f6e195c99387090f3a01d49e58e7320a93a5639487a127661e943db84c71d2a18447c090fd0f5a40cc1d1820d0f721c9c2f187af0f46013c95d8f3b1d4741941ae8319063e488495581991d453cee87e87ad098e3a543db903307461ee439387af0c22178c3d1820d057e1ca49d987a522220d3c38d8f3aa0671edc87e87ad057e131c3088f8127261ca43d093b30f4a48c489e9147193e0c7c72a903306a24e847c1915b1f1a4dcc39387aea0671e8c819879d00ea376279dc7a1009e4aec9c992ab18664b243ce8f3b07be4b649dc8d8324ea1642964c10b023a35c2955c4e909b630cc77453a189d2392a87ec65721f94ece71d87b70ea21d3c9d993a125561ee42ed875f1fe64b2415f83251f824b9483091111b821e747de859109be3c2a964c74f0ea24aac3dc85db0ebe3fcc9d993a10e521e84964918f20c21e748338e511a5a34947a79078a0cf463c3dc8e610d823a0496e8f7d20fa1ccc83490671a4a1642964c7ad25561ee42ed93a10f6e1ca496491531a5a0eac7d152c98f5a195c3a7875125561ee42ed875f1fe64ecc9d08e61259234942c8925920c21e7426f8f0b1f7a444483293bf1b7e1c6c6b952598e9e1d4495587b90bb61d7c7f98e610cae4b2469285910f6e0d7c61b90171ce14b269d087291a594aae3db93a125624d149d987b727424aac8c792c9103e444469290610f3a398427281411e3637a42c852c9a7421ca469652ab8f6e4e8495893450f6e4aac40f93a125624ecc96492591be14b263db82bf259149663d686570bb23e0473087b72556207c69293b30e9e1ca43d08c3724b23afc38d8e710f5e4ccc2c885511ea237b46b98141027e3554888809d027639ea999c4db0a2a4ccc6b952aba7421ca469653a1a7661d443a787290f424e4c2638e5127421ee42ed875f1fe641e47a7c4e9021a16429d0c7b72766131c39487a1274218441d191a99f0246a29d9c7510e9e1ca49d98f4f0f72176c3af92ab18c634b46928ff30b22405c71a86c11ef93fce3dc85510aa63fca71ac7b90f6e405c71a8fbd186d3d3e9d987b70e524ac47a787a31afe349469652b18e520e8c6964d7fa7661ca469687b706924ecc61b874f07463c6c9a28e610e3635fc2728e350f3a463c3658075256241526bfc591257a37b271ac7b70e9e1ca43d084e909ca136c3ce804500ea38d415f8d7e9c6b1eb432b8ebf20aa39c438d87af1ce638d46b953b38f6e4e849d993030f6e131c30890af24621eb4930c6572439470666a879c9d830eac1d08ec0a43b1c241f49054986730cc3d04f1b9f02081c6f84c33809e446c6199118a4fb161c2c98077021a43940d551459e1645126bdcd7b0f4546168c28600a7171eb432b8d2d0b6e1e8426390fd1ca24e2a87ec5b707d21c2482a4d2d8f6e34b477290fd24fa16d478d9065243a370403b80750f3a13949048587223e1c6c39091c10e8e1ddc9018d730f46356c9a49260a43b487487e4f1b9a5a3b9482e527da1fa49f43db50fd8f5a195c87e80750f3a4c9c78d8147029a41e278dcd2d1dca451a87ec7ad0e121eb487e85b51a5a3b948319054a1fb34b477280a921fa451a618c02d1b9d34b669687b718620afc3d093610e4e1c6c390921d0e961d1c3d78dc100ee01d403c804f24fa1e7427285b525b6148488f906b0f4635cc9a491651b1a356c83480ab1e360c7c0d981b10f4a31cc9904d2da38230c29e0c4ff07ae148a8e0c7b7057e1c6c390927d0b6a48746e0807700ea1e7427292db0f464d249c687b9223e4b3290ec7b7057e16d490e906520b949f615f8325228d30c63d686570f6e1e84618927d057a1eb403b806b00f201d43ce91c10e4e1ebc027871b264e1c842da93c10ea21ddc9529069228e4efc64f90fd23a634b47b884c10db53dc66358d891ee24b3c87f8c95191e1e9489b8fe69a5b36243db83210f421c9c3d7804f26c20bd46968d6f0d92394483c90cf21ba405496587a5196244da9e0c71b1b824f043d653bfa77e1eb29e0c58720ce1bfc9e08e70a4fb49f439387af009e1eb4035807900ea1e748e093071ee24c9c36c933118d631da998c7270f5e013c38d93610f5a01d43ce872100f201dc6e08f251f1a4cc46c48c93192a323c3d28f5b226e381c92b91210dfe419c6b98e798aa2164292bc7a51a5a495c3a887771fcd495e92b8e791add49f639387af009e1eb46e0807700d601e403a879d23824c1c7b89361264e16a43d1927d1e4a3e349988d8919263d6c7038f729fcf1e9475e8fe70aa2)) (q (ReplayFast.packedGroup 6 0x455e115807f21ed323615e83a126913aae58b8b151f4a2bea909c79f21be1ab473586b31d76484c2c44e5b9eea482a95bc79f08a23cac882919b256d460e3b58ebca0871edc97390429b3f1edc9738d9f1ae1470639387b0a2571a447d1503785ba0e2a902cda5240a1e7a8cac7b705624652673c7a519ce40dc8954ee58f620af47728fa2a257407c8954ddba67e376a985c02b021e053a9b6cdc1088e4db299fc41108164cfc3d04d9185d635b269dcd1b1a76400c6c84ce199c21e8a992c7a5152247cc99253aba11242d49d54df58f5e09fc6fa4c75887231d2878c3e921e13cc6798879ea4e349c43d24df58f5e0b9c79a50739c1e385c71089f12126296c76e909b200e26f44e989ed273e295c85e90b7273a2c0484a8a5f1dbe427484590b1216642ac5829171187a389483990051bea4c2a700cd1324153cc680f9106a24f3bcc893537b8bb6184292ed25d125d407680e937b1e61469662d8deea1d739bc28c50498756451a6a4cd5122123f546a49048a27f1ca43d04e05a16e381454893af276d4c0e72a8fc8a6834d043cf526da00e4ef63938729277a27fc9364ed79dae1e7a74bc3ab01f2086a7e4cfc90f414bfe97f89fc9fd71e840258fea98df1e7c68a8d190872482a724cf811c9130f65828c3c98fb31f43d14e3b9c7631bc3cf8e97260644fc3d690eb0e524692875c2bf271946966379303234a1e7c74b85af21d6130489f87ad057e39cc70091051b8202a410593610e4e480c3d7852124124702700cc6f0f3e3a5c98185af21d644fc3d68e0107ae13fc29084e90f3a36dc637879f0b5e36e42ec87a526c21c9c3d782212502363474993209c0343ac6688c6f0f3e3a5c98185af234a380489f87ad1ce61c9c90187af0a42482427483ef23de0fc46e0918321d2333289fc79f0b5e36e42f085df098243ac1f090df1f461a641f383db0f3a44fc6db872924a2343c3de90e922d6082c9b092031cb5494632b87091ce1396e72d92b49c031ca43d051a58f3e16bc6dc85e10bbe130487583e507b2469434d91d70f7a111c874ce75198a43a28d2d0eb07d21eb41ef879d0f3e38ec952914706320c7c8d24f97a6c21ca439387a10f5e3954025914aa34b16bc6dc85d90f4a1c9c39487af26c2480c3d0804b234a1482981d0eb057a4c0c7cb90651ba23802847d3610e521c9c8474f978b5e31bc3cf9303258617643d290eb057a3e5c1f487ad07be1e74019925126c21ca439387a10f5e4bc46e88e9f04424c5c18c8eaaa4a30f7c3ce81170e521e827cbc79f21d616bc96185e10bbe12e4223933d228240a481f8cc51ae6416439c864f1ce14c0e87582bd0f7231bc3cf8e971c7616bc73992690152370489e9303205240fc7fc88230f3a3e5c03f92511be613046dc8c8d1f021e947388ef322ae449c1c091d2a4a316bc93487b91b723d9c73887271de61ebc8ab925123a54c0e15e92692406397274bc5af098238e281fc4e7207d38ee2d78e3b1d061ee41d18e969d0716bc2f18db89c7738ec3cf50eb8b5e470c8754ea189723a847419302a387136c27391c2a1d716bc94a527d8e4e1ebc39487a1021a4a7c1d08ddf1d1d4bc6025879d09724bc29e1cd3f1a8635148b94c698f721cdc7de8c6927861eb27bdd0ab1ef537b62a487a303de37b2895c5532255418632b87b09d2b0af43db5261a0fa3a0271ecff30f4946a63c48e70a5eb0f7c019879c9dd30cf4774503b89b640ea646c5d91919394673085929ba30f7c1f4879d0f5a00cc6e84d2d93da4edc4ea5359869e4d626d2ce3b0f6131be71d87b0a30f13a427292d49bcf370403b8586a4cb0bc49324cbd857e32f262ccc5918ae379a90bcdc100ee485a6f5d07d0aa615246f58e689b5f36bc8c38c6e9c9342bc72450bba17a42ec53490c31f8e369266cc2bd0f6d30ee2a88c3a9c7716d471d53b38e6e4f0a71dce3b0e521e849d98cd91a5a394497a53b38e521e8466c8d2d1ca24ecc8d48d250b0e13a483c51a99a5a1ca43d08cd9268a46a43084d2d99b24d147cc8cd9268a4ecc6968d25041a161c9b0906c9a5b1ca43d093b31a5a4e4c71e85870f3a4984274804500ea1eb496a87270f5d336666c87b69d3b087c74e4cd999b23a549d987290f4241843ce8d2509ca49f2830ccd91d2a34949d984c70e521e840229061021e00ac03a918f057e0d7c3d6865724fa30dc272851521e64d448754cd98f6e3a5469293b319b21e7427285870b2601dc946871b27713366263807519b202a4739802d0f5a195c384905499b3131c03a87290f42011474a8f1b09820d7c15b82b1186e33647938c8b26ee35b438d872109b6440461c91c29d2b131c3948d2ca76738ec39487a127661e943db8e9527164c9c7289063009e4aec6198e37259e3f6488887a3103e1ee42f18c8ca59f1ca43d0804f231e0c0415f82b705621eb498392cea0c71c9c3d753279d2a1edc9c587290f424ecc3d284c1264e418c0278ea3259e4eb4619820d1002478c8889191103e3a943d151e38642478a751c07905da3c9a831c7270f5d4ac62a584df0b214c9e26087290f424ecc3d287b7056e0ac4993804f259d4c9e39387ae98671e8402792bb202a30ca9c5ce950f6e4e2c19282bf228d4e2e394938a9d2b1ca43d093b30f4a1edc74a8d2d1e364c9c9a28611256208341d587b90e4e178c3d787a3009e) (ReplayFast.packedGroup 6 0x33946628ccd1bf236ac20b4e1b98563e440d891e09aab14843d885191aaa3f048ed916b0cae40fc88f8e1a9aab463c93a87b69fc33f843db4d0f8f62193c6878e709fc34dbc3d081870f6216d4983851907ba148465c8de11b4a1e7c1058fe1215e37046dc90e921ce33b43de864f1ce2480c39f87a321961ee28c2c7b7231e49d27bfd2a322b140ce6e090329ef315547bc4f118f6246bc7888f0b19da33942de8f7f230a37e29b7c7290f614cb682c87bd0a46330423c4d498a3235242914d518a32148c6a8932c9d3717842f48e9a9a1f343c3694dd9a43a161c6e08dd90151373695a85210f5a41940198dcca66b44f428c4cbd997a1eb28edd1e723b548769c98586a1fb0afc87e5307a60e13843d050afa31e49d2983c20d0416061c98387b70f4a16d485793518f621eb49a887af243a13a499a8e7120aa1c6c4118e7307b60f9c3ce804b25064dbc6aa8dc1248e39ea9b7c7b11b4a1e7c941936f0e763c1487353358cae1ec2857c2bf0b6a3bcc85790689de736946dc879ea43b1ec4952918f24e94c1e3db93071f824a0c6c687ad09d21394833879ca60f4c1c0c387b70b6a082c10692e50f621c248c784e50f3a136c27387a3107e487473890551856405c7798e7301264cd47c353078f621c6c0c384e90f6e16d410592e509ca1e7426d87b1030a062c96c9283260e454c3d653078f4636943cf87b10b6a4d4498387af00963e4c32b90549f271ebc6c687b11ce60fa47c98cd918ce0b6c615922726c23e5c7b78f5aa2a713a43db92831b1a13943ce90678f624d847cb8f6f1d253b86272879d09c213a4770936122954b966d2879f0f623f0471d85e31b713f0638d87b0a4eb36943cf82bf057a4c1c3d64dd99ce6052c28c4d5383de07a49104f238f3a01d49605033997a1e727f0d28d0a3139467288590a44348843d187a50a923f8469290331b4a1e9c7cc85ab0b2140ce6d280f10f4d3f866d287a701e21e8c2d592210f461e942a48fe12066163a7f0cda51f321e9a819c74f0f621edc6d287a724421e8c88692670e364d2a995cd030db14e862d693930b2546369c9918ca63f1ec426d931f1ce148863db84db09ce13a43d187a50a9248849d087b12656392a9d0c7a52442369441a87a32742442c7b590331ad239c42858fe11e4535a63d187a50a9235a46a94fe19b4a40cc26d84e7106a1e947f08e88a74303c49104f3b9a82351c6134d3f9a7e350c6134eab96023aaa7b5c5d91ed53c3e0c38f0ea06740cc6d287a6a0671e8c3d884e90cae1eb427087a10e4e1c6c83c87af030e20d427291c30f3a00cc272879d009e13a403a92c0a1fb195c3d64d1f81de347a67dccfb0f49339e2208ce6a7674ecc3d853999a264e629e5cffd0efd491e239918f1b82491a873cda521ce1e7a7bfc7a51efe17ea7b2c7a7249a17f26fec7b90f461e942f681fa9ebf1e947af8dfc9bf31e8c3d2819b1bf137ee3d7879d046237ea9cdd3af2735347e0538d1e9a77344c69d4d059a0a1ee267dc4f119f54a9e0b192a69e6301147984ce79a2a339a90ed21d0f6149ae2da8db8a387470c94a5303a6061e82654cca90f4133563948cd4a09341243db4e498bb63922889d1130f39408e39487a09f0b3e143db52c38b6a4b0a92dd18f0d3946468c887b698cb31ac632536fa6de1ec2874cda521d139d66d28e74a44336943d34f699c1e3da29cccd17273131b63d285490f6e4cae3d283a30f7217b4995875f0a6a45ca7f0c50b221633a479152af8f6e0afc82e4d5389ce4a0c6a992ae9e2749342ed91149c5f38bc82f4cdb805202440554cf78b0e33dc2c64e959d2a02a29bfc4f326fe399264dce6d1f4d31ce80c838a9c3f387c7195399a732322c3cf4f7ba1423dea953ce5502ce4a9a955d24d03d240f29c9c44727253e3602587270f5d4a8e18c831f1ca933569b0872719aa1eba753cea70b0e4e4e9c9879e9af31c6c3908d729a5b3b748548a6914ae3f1c696939ea3c7478c3684ea580ea32f28f1c69318594eb691890690f5a1a647d14d9595221e948f9909514be45ec70b8e2113e2424c52d90a7213a422c48b8c2f216642ac3d18a6926264acc76e8d7521364e449db9007216e4c946ca4d1f8f5a03dc0528d1ea7233b2c9c890ba9f1f193c7c74e998f3a4e561ef85b3272a3a62751c78b1ce1418e7558b0d23e642546178a5f216642ac8ba87ad20c638cc9db8fb11aea24c4065892e9fb33fac3d752cf8a3e20ac29051b9a3721eda716c7a3069e38b2831ceab200a38cc844908d218640044f289e302be054c7d84d6b9ad63af2798cdb71e613cfe6d28f3f0f3d4c9e8448e091ec22a4292ed25d12614e2e3cf8eff22094d8e61c840926c530e66db8409223144069bb83a70f6d4dde9bb83ab0f6d4dde10392390f624ddc92688070f3e4bec7fe879f0e52493440387210e3645cc39387af26c21e8410081c91f3e41443ce845120ae39842d592b0a6ef1ec4403924d0f3e1e8c0f187b707564bea97cc7b90d664be29c2c7af16724e1276dc91726263b6a645c931241a24ba8e9ce331b3544963d2818d2249444e115807f21e54ebe7078e17137a274c4f68ed323e64edc9d787a4a147426c8518a8f217a47cc8894e3396062bec58c8e32a7374e047078e17137a274c4f9938f14be3b7c7158a5b1dba4284845939f14ae42f48518e052735))) (q (q (ReplayFast.packedGroup 6 0x3e82692cda50f4e48840788d251b821e843db92411f9a466488587b10f721e9492690d125c63d0438d87af009e393473992930af215a49329074a5273494291851b25264a0a726cdc12726319405480b3057e0af404587ad1c9a4a6a910cda50f4e03c49108da51f321e9a910cda50f4e48846918d2501e2442a691c7b71b4a1e9c07892210f4649d488b8d2307461ec49338f410f721c8438d922f0f5e13a441a902909ca4b64693804f2522494479187aca4431ec49108da50f4e1edc6a987b90f461ca4393871b0f421ebc02790cf1b8234949c980f1248216ac8e18e7301520afc7f182bd1c9a1eb2867c7290f421c9c3d7804f0e361c846d287a71aa6493491087a326c203c486785ab23d240a4274904509ca4b648b981c90f3a4df43bd9239186701d487850cf8e4e1ebc39487a1244236943d387b70f464d849338d571e1e433c619879d0392363491c8d790b5a4ac28f4c71b0e4216ac81491e90b0d48be6d287a71f321c6c3909275222e3494917524b9b4a1e9c07887b11f321c6c3908dc124961e8c2d590291bce1ddc8de9117245f499c96d51bda49a354c8b9524b80ea1e746d287a701e21ec438d87212496490488591bd1aee1eb4384922ea49736943d380f11f320e9c9258f11279648e2925cda50f4e03c47e687b90756494c3d88bf9074e301c8fd8ba5262637047cc8a4f0e5227fc38d87270e421d443bb924b239a078c8f9911724ce4b6c5348f6915223c941588351012635ec61b8ee31f06374c2dc8df89e4b3694560872913fe425452f8edf0e361c8461389cb270227c48498a5b1dba428484590b1214a42ac84d9007160a45c48bd80750f3a01e479293bd13da274c4de8e191cf6380a7b4cac1149e47cc84a8a5f0f4e03c43d88dc103c64b6c5348edf184e272c9c089f12126296c76e90a1211642c485290ab239a3f343dc9253174a4c4c03580750f5e013c59c93611ed226f44e990a3200e2c148b890ff0b7e16442dc89172472074c6bd92891e4a36249248c91272e3d6c87c90851be6202484192eb0f5943fe5608a4f23e6425452f8a691dbe4e044f8909314b63b74850908b2162429485590a3200e2c148b887a703c647340788fcd0f72494c5d2931300ea37043d88ff325f216442dc89172472074c6bd8f251b1249246b7939721064212925c7770ea236943d383ab074e03c47e6806b0f621c9c3d7804f0e421e94925924d19323fcc97d8ebd05624a2487f524b80f21d443d2924b151e1ddc6d287a701e23f343dc83ab24a61ec45fc83a7180e47ec5d2931300ea1e746e08f99149e1c6c3908c270e5227fc560911724ce272c7b489bd13a637543d693b323761c241f086571af24e8c48b851f1ce24aa48718cfd0f12369c7ac90df0942252a6eacda515822a3c3d380f10f62445c93387211f32370438d92db14d2293c39489ff184e272c9c08e1d14be3b7c84e908b216245bc85587a513e64bc452d8edd2136401c58291711f9a1ee41d5925317f20e9c60391fb174a1c9c3d78dd506ba0d4479293bd13da278c99181631d393da68bd879d1c323da473dcfb9122e4aa41ef85b925b214626eac2bf1b4a1e9c07887b1222e499c3908f991b821c6c96d8fcd0f720eac9298bf9074e301c8fd8ba500ea1e7403c8a4f158230dc888831f2646375494bc3df0b7214626eaca8f14d21ca44ff871b0e42309c4e593811c3a297c76f909d211642c48b790ab13e2424c52d8edd2136401c58291710f4a4c4c48b8f69137a274c4f693bd21aa30ac6ea4c998f4a1ddc3a887b90e4e1ebc39087291b4a1e9c9b0924d04023fcc83c90cf234e4a6464c9296a37b0afc6d287a701e249048858d7720d24a948de81b31b574b3c6154df99856147a788c5b9243939f62d58e7ca0cf1b546988db29faf16d430851858f4e03e47479101222d4cf63d381e9073e445288fc3a91d1d4bc68498e2b13fe42444f651d397be1ec46a291f5239e474a961c7b70b6a3ab47f092c3097236949c99105228236dc97887a526f616f43dc858d0746447c94f52f1a58612e46d285b51d5a4bc43d19393228217147c0933d09d2161c9af81191e7a447c8329185074e44449e593591fad4cf625c8da50b6a3ab49c991051b6e3f8494f52f18b6a3ab47f092f11d4e13a494f8da51b6e4cf2978d2f10f6e16d47509067223f16d479e91852719419e2da8ead1fc24a7a978d2f10e4e1eba64fc7b706324aba813c7a50a9217b475e4c8193aa3f1c9db53278aa64b828e8c61f27571d4c8694fffa31e4dba6d3d09522f6385c6ba8ecb1b4e27c48498a611ffe27544f6939f14ba429c84e908b185e42cc855900121862964854909b200e2c148b88c3d27224eac7ff9001218642348e88fc714d136a66d493b72002430c8469326a0df1edc82e910f231e0d248375275a4ea086a75aceb521ea32048134e1b8f4e061c88a4d559cde1eda728ce5122814dbe98390fd0da14c1e1d58e9701f249d68858fe18f6208347f087b7215e4e327f0c7b11fc2463c93a87b69fc31edc7f0879d041616d4106930726de1e840c38d550f5a386c08b8ef3228e41a47228c9f20ce1e9270dc5b5041608349b787a11fc21e740c393070a3235543d680331de618246d28fc10a4237841018dd920d21d3c8a387b71c8a399418f87a326b2386c1f2933d2726447c2c891411e22) (ReplayFast.packedGroup 6 0x446a95bccf72209355e19e8d56987342e467b818718723bb495b92109c473b9488a4cbd997a1e72825ccf7209642e27f8d0b91b6e10447f84cf1a73e38a44ff9091200148163d38e8f1d5b0eac3db5341a6c243728b2c3e11ce643ca9c4d3890da94b0e85c8cf709721ec49a292c30f6e1d448b28f81268216d47569393215e3a5c36a92051b6643a46788d0b08f241642f385df1c454b0e96187a10e521ec2961d0b925861ec28b2d0b90b6a12e43085341a17216d425c86112682459477083df09ca463c2da938d0a3145963db918f2682459419286970f594d069a086970f594d069b093410f6134366868d5f1b5d4d0667b90b91dc20f7c27287b7272612e49a087af231e16d475693451d421e8c9868e450f4a39d438d91d91b6e30e43d090dd25764144888901526b24ee47494ee1a17216d425c86111dc23ccc3d04ee19dc21a5c3d64ee1a172463c25c8ee10f4a39149a24ee18f3a1ec43db85b51d5a3b8418f831923821ebc394930e9dc3463c8a3879d1dc2047411393611d853b8685c868d0f624b0c68e939321ce483480f87b71f02463c2da91111d421e8c9ac8ee1274d3ab685c8fe11d59376e6ed90b89b8b463c83e9068a43733dc85c90dd1cae36dc3e9921b2209340668c8ce6a6df33dc882919b0b0d3b9685c8ee50b6a13043085035875203e493a4d91871640dc6c84ee58f6e49349838ee50c121ec481a936f0f460e9c8e08d01249a4d846e290650b6a3f8468790cb20d21ee474d85e727161eb432b91a921bd4e2e85c87a5074e49d43d79065064a4a8c290851919724e2c2288f351d0e39643bc935b0b1d4e2e85c8cf720ae4e2c8284f35a17241f43dc87af1b824e4c220845708a239ac616879d01ee41ac7d48df30096088405687431e6a45340da90c505d6489a772c6090f624dbc72250358bc61ee42ec87a5206a0e9c8e087af0c1249349b08dc5071640dc1758ddf1dca1eb4951880d1f1635b41a390689dcb3f848638ee522464372752ccf71d49340667b8609249a4d846e290651fc213a427284e109b6139c8cd879d2232012c3d787b1235e3c2c3dc839f24423a9632a904c9b8b37143db4d2598621b4a6e2c3a71b8a451a910c0f924e937166e287b10f6e4dbe2da8611231e49349b74dc5898242e27d8d0b91a32346c7684c359e8a1e72787cf0f0f4d38c667b8948a17333dc3cf4d939b2642e471853a79f06456a696c7b7057e46e26d3d095185e45ec70b8e2113e2424c53090b3215635d476589d313da4e7c52e90a7213a422c8ba8da7272234b49d390b7213630d49ce90071f6237127ccc1e324e94eae7358623275544d689a8ee89a831e8c6a08d471c8233a47fc51359b063f3a778cd471a821e8c7fc8ef11c8131ee3d184f318f5384670891349beb1ebc19e8df49b5736ac28f4ef38b6a3bca927d24f0f7136968c786d8a28b45143dc4e9386764c5c10f859109d23a4a986d30d0f6d33de67b85b90f6e36943d38f9907560e8c3dc83a70f621ca43d087270f5e013c9108d251d4a48e40788d010ea2492c9c18dc318ca39cc15b82ed26e643dc79387ad1c0e08ac384865720263efc876879d1a42330c65f8405219a39c2680cda50f4e1edc7cc83a724723ff43bf4f999f3248843d88da50f4e1ca43d087b719ee340493385b901e249d4971883524961c9c3d7804f0efa48e489e8dc31ce6147a7ccd2211b4a1e9c3d887290f421edc67b8d010b7203c493a90d1249a3f343dc91990f4a3e6441a924b030a062c39387af009e1c84692936124ca16247f985511b0a35e490a93b30f5934066d287a701e2443267bccf70e521ec267bccf70eee1d3c3a88da50f4e48843db8d2526c21ec468080f11f323f3492083ab263e1eb4836870907d2195c9339054a48336943d380f11a021e843d887270f5e013c91087b724ea490489e92e30a42482428d84e918661e7298fcda50f4e4d849108d250f6e33dc3a8874f0eee1ec47cc8fcd20da080493387b90e4e1ebc38d931f1e2a41142c892db1eda4af4832874b25b244442ab918f1bb941163d0804f09d241149418e9f254605546c691df1ae13c566d287a724421edc3d08fcd0f723e643d887270f5e013c38d8cf70e9e34949b087a5187635e478592d91b1a3c546f4859109d241142728c6d0f3a08848a68e93196631646b84de98ade4af46f4506d8f4e41b488b8591249a078c71e531f9b4a1e9c91087b70f423f347cc87b119ee41f41ae835f06a24c7c88b81e319314c7e3dc8d010f421ec439387af009e1c6c67b87770e9e1d446d287a71a4a4d84933931f0b224ee41ef92f50f3a373c94487451e414a263dc87b11ce23ea496c85571cd54c7e3dc87b109ca405c3ce931f1f5240947358d81251149de3a38fa89a031e8467b877d0e9e1d446d287a71a4a48e40788f991d4a16446d287a70f621c9c3d7804f1d4a48843db80f11f9a1ee4692924b1b8639cc9c18c65056e0bb49b990f70f5a08ac70387092026340478586571ce1319663292771ada463c87e82bd1b0239ac36c538385be4e0a6e1cc65015202cc15b808b1b864352752cda50f4e48843db80f11f9a1ee43d884e5202e1e7498f8ea50cae1eb267bcda50f4e1e8491087b71a4a03c47cc8fcd0b0e33dc3d887b909d235e439390791c961ebc0b293b30f5a485c8c34d259a4a1ca43d84fa1a44e)) (q (ReplayFast.packedGroup 6 0x42e2741ce8321714c2e26090b8a17738c485d500b9c62402a843d08721714ede71893b69d9738c47654e179c62385a91dd23b217149ae93590b89c4f38c47134ef99df242e2956d2ad217136e66dc90b89f873f0c85c4eb19d6242e262dccf7267140f681e90b89b7b36f485c4ed999ee3b6262bcdbd21713f3e22890b8a51f4a3c85c534399ee482a6d9ccf71b65441667b9104a1c3438485c4d219a4242e27b0cf6121714bee97d90b89e3f33dc78f4cfb99f642e28fcd1f92171483e90790b8a47b48f485c51f1a3e242e2766ce311d9938267188e08a09b33dc8264c69888e42e280fd01f2171415e82b90b89b9f36f485c4eaf9d5e42e2795ccf71e5534ce77590b89dcf3b9c85c4efd9dfa42e2780ccf71e013c1678290b89e0f33dc7834eff9dfe42e2768ced121713b1e67b8ec69d8b33dc7624ebb9d7642e288ec40121713c3e20390b8a043101485c4cf5880642e28b9ccf722813c3623f90b89baf375c85c513199ee44c293ec4bf21713a5e20590b8a653102485c505b88ae42e28aec4b52171487e25d90b89c6f130485c5347897242e2821c44121714cfe21f90b89873114485c52e7890e42e280ac47d21713d3e24c90b89b93127485c4faf890242e26b3c48b21714ac624b90b89f13123485c5185890642e2883ccf7220d4afe67b91049a9742e42248439278e31d294fceef253e42e408784510f394a7e85c8eef08a21e7494f804b0f5e1c9c3d8529f830e4a7c3d84eef9dde352c3d88187257e445c73a8db7253d4afe77787b1030e4afc73a8db7253d4afe67b8eef1a961ec495f8187221a3bb499c8db7253d3bb667b923926ee4f2a777ccf71a963bbc3d287b1257e061c274810f021a1e7477687510e9e46147c4924d03d24ac42da85ad26ee4432958cfb1256245127c4d11724ea16d41d18fb125621ee42f19144a30b42e4083811109d2352c77787a5030e1e8c0f191170b6a130473a8f83230a3e22776d0b9021a13a40c385871dda16d46b34d4b99ee42e477787a50f624afc6a5818726ba44148a08faf230a37246728f4f021e04440868107202a1e747bc92e70efe3bb49b08c391f114b9e973935d0ea21d3c99f87b923aa463c8a39043040a1e8c9a39144a67f0e8c1a2910e9e9f33dc9ae8187220a36dc94f87b09b9333dc0c38eef0f4a4d7488291851b6e1ec46e481e30f464a7c2d58f4ea30b42e46db815b230a043c99f879d0f5e472c95d51859b6e05ec88d91849b9333dc6e48e37030e3bbc3d292bf26ba44146db87b1253e043c08881070f3a472c90f923926c241440e885ab1f11487e2dc8e3799ee061c9ae91051b6e1ec47a7929e9b9342e47d785b51b713ebe67b935d220a36dc77787a50f62061c92693610e524a7c8288111020e056c7d78d8d1af24d1c7a785b5217233dc95f8d4b26ba44146db87b11dde1e940c3929f249a044408393610e5241440ad8faf1b1a35e49a38f4f1b921e74202815d23364504676911507461ee47c78e37247207447c485f70b2a487a71bccf72172352c9ae91051b6e1ec477787a5030e4a7c08893610e5241440ad8faf1c6e05440ac87270f5e48ec68f53479ef2152c7c44eef99ee42e43d892bf1a96061c7778751268e1ee43af915d26ba12ec82d84c126ee445a8aeccf721721ee48a0920b1cb6120c8ae505b9b7a42e29a3d0b91dde1ec46a58187074636f467b83a30ea2396c32b9347255e1eb2777d0b90f624afc0c3872724661ebc3dc83a31dde36f482d4eef830e4afc3bf92330f720e8c9708cf71dde172461491409c0333dc68b8e009a97352c95f818726521e8c8fe8e96a6534ca43d28d4b24fa1524970527d9a964afc99487a50f62061c919927d0f714ca61d593291e1a1e8a994c0f91f313c3685c8d4b1dda0eac3d881871d1e1c9c3d78ddf253d461619b87ae9a97352c3d891850756061c74785b5260e493407c8f990f463c3415e90692652448c7e9832126c21ca43bb8e5722e6152c7a751858f4a461467a9021057a03e41d581871e1e4934722911c9e1f0af41d59147268e41a483e8e670f461e942a492a501f23fa47878d2b1a6533d61d581870b6a3a3a699cd3308c230ac8774f0fa1721d443d187771f8546161d58187230a16d47475185857a0eac3d891851e1e398486881ef249a1e943a8874f1e3a33d2787c3ab030e30a28c2c187230a3a5a78ec7b90e9e41a42a891c8a30b408467b924d030e18448c2502181f20eac9618187221933d685c87b921a249343d2913b1d7a164467a9021203e3c2c6978f1c994716d42c685c90efd30a685c935d1851340685c87a50f7239a43af8d00a57f33dc85c92bf067a0e9c77281871946386c9268f0f26ba373c3ce84512396441482b936320a21dec08890151caa05843d287b1227615442a487a303de31a46bc4dcfa57e0e9c77281871d1e355c6e78cf71dca3c3c9ae853b2099373e01593471b9e1ec295fccf7074e3b940c38e8f1e1e4d743d792bf2686413467b879d0056043c77283a7030e3a3c95f8ca31e1e4d746db8ddb22363f3c3d8815518ae316c3d2930b1bde49547ba83251b821eb4348920aa34b36dc8d2911a99470e9c18d910f1dca0e9c0c38e8f06363c3c9ae8ca30f62465c8c79146a32f1b448cb8df321fa1eb401b9148a39733dc8e54f779eee42e26e7d0fd1b9d446e85c8db70822) (ReplayFast.packedGroup 6 0x3d848bd8e171c422c2c3d690b10f4629a4989916f1aea42ac76589d313e64bc49c78a6114b63b7c76e909d2136422c8039175187a389469f90b7273a2c047558b311c6648b48fa85331ae534fe7b0917b1c2e3b2c4e990bd14ae33c49db8d3f274639fc4ff9390a4bf497c3d14cf19da633c271dc7a10e521ec274ad3b7200149a696192691d293ac63d2815b06f63ac275bc09321aa3d1415b82eb1d6d39e661c879ca38f1e948e38e789d833b047728e3726893b063d087290f614a9671b92a49d071d943bf4c7b9c6e31ec3d08e831dca16d471c4e838b6a31ec3d08e371c724a7c3d890af1d063b043dc871b1c76432c3d14e839d0631ec3d08e371c724a7c3d890af19424e348e087af1a1e4a947eb86570cb61eb474393171e5648246f08ced0f723e0467d87a5031a480c3d14cfb8b8a170c7828cfb0a0a35e27c0cf811c5a1764782850718f938b690187a50f4238b463e930318a64a2a676cced1f021e842ed85e31f3a1e9471693031caa13a48ad85191ace47da650c7b1215e31ec3d08e371c723f5c7c083a30e4e1ee43d785db0f4a3b0432b87ad1d0e4c5c77f90e127964d6c6508e549d833a0c71b8fd70da61e1477f877e98f71ca43d84e839d061e8439487b09d0716d4741935d01f238e2741ce8318f60af42da87b1258602a47398ec107564c1c8758f8109ce3f02760ceff1d060af43d892c3015239cc63d85b51d821e949728fd103561c6c2748117277243843ce52e59d060af43d892c3015239cc63d85b521d613a49728e8d0f453b0673987b11d8239bc875906b26a13a0e7418df10f623bfc99a8c7b0b6a39bc2908e511f564c1c3908d769d0737c403e879d18f60af42da83ab07421ec43dc8e83227e457c2ed8fd124d23c6c3d187a51af6476c77f90e120a61eb4393871b23c21ebc9dc92a302aa056c98b8e7325de35c49ac8ca7234537c603e84e50f393f063d892e51cde1e8c28d8fc11be24a1c9105335a66a3e0481a85b5261638e299ac5b5266a1e84772915ea66b1ca43d84c7b8f6231ec39487a09fa316d41d08fd122bd31ee94f8e518b6a38dc71c52a59fc238e28c1c7a51f12460a730d07d015202d40d987f51fd135063dc8f2f21961ad48c786d49dff3bfc39487b09d2341a4918918f1d213bfe77f87af0e4e1ec277fceff1a813bbe38d87b09a831e842c287b70f623504777874f0ea215f473085750b064a947288c7b24761eb498b8e87057e1ec41ef852324761eb43db933507461ee49e39343241a4d2c7ef8518a6971c6c3d84fdf8f4a35dc9ca92d90f46360c7ef4c7b8f620eac9838e6f1f8235dc29052a58b0615d42c28e610afa1d443d88d410f424a9491c8c7b0f6e3bbc3a7871b26960eac15e80f9260e39bc6bb8e5ca6971ec43d08d41254a48e47fe871b1cc2161495f85750afa160c72887b71dde1d3c3a8934b26ee39b495e8ff90a32148468787a319a2378465c818d23f247c463e92f91add4dde38d8d7726ee4e1a9a5c71b1a821edc3a787511cc216142c187a525f6396c1d190fd26964d3263dcffd0f421edc77787b1249a4c1c72892bf0e363424736c7b7260e44f43848c370e8a1d2c96c83a30f5a41f41af8fa91cb63dd46c187b9262e39b43d2920d18f63f7e986818d1fbd4a963d085850f6e1ec46a08eef0afa39842c18fe11fae42bc7c08e45260e1e946ef90e71cea4aec68492a50e120e8c3d687b9262e328467a4d419cc24d1277fc7a10afa398477f8ee51c713bfe3d387a10f6215f473085850aea160c77f8d411c36394495f87b7206a33ac89e8d089c27384c8784d09998a343c28c852119a232e46844ceb8f6e4afc66287790f6233ac9c3913d0a3233448df5387a56a14843d692a5270e33a4708918f06921b443a48fb4a37f143c65c8d0f237d33ae3db8cef19d61b548c78dc520d23d4c74051bf9bc21ef2684cced1a121ef26a0c7a7074e1eda77fceff074e1eda77fceff249a1e8419e87b11cc216142ba85830ef2415c88c914b03fe061c6a081e903de1e9489d87a30a6a14c496c874f1ff135062c285750afa160c7288e61257e33143d887b91a823e643d2913b0a6a4054298852d25b214642908cd1197243347828f7d1a1639c26a0c5850aea15f42c18e511cc21edc6a091bf20fa371483492311d230af474851bf8f7215f42ba8fb5237e4dc277fd24d0f421ec42be8e610b0a15d42c1810d022e1e7477f81e903c61ee43d193c1234e1de472892bf223a40847fb8fe91f6a33ac8664ff78f6e398483e8dc520d243f47fb86d0a6e34dc47f451a7874e1eda77fc7790f42045c3ce810d035249343d8857d0b063bfc8d381ff0f6e4a3499a4eff874e1eda8d3c7a102320cf473085850aea415c828874f234d33d63d08d7102124c0a787c7a31e1e33d477f8fc522714b7e96f8586a78f487c68c93c69c6338c46d34da99c6236a485c4eeb9dd642e267bccf72671419e67b90669ca333dc7284c819c6232029c8ce3127214d8e9b190b8a4bb497485c537799ee4dda955d2ab2171418e71890629b2b38c46ca4edb9c623b6a880ccf72201483690690b8a42733dc9094c7598ea42e2637ccf718dd450667b914099cf339c85c4ed799ee3b5a9cdd0b91c624e6a72dccf71cb54db69b690b89c0b42e47188e04a75f42e471893aea41733dc9055073a17238c48394c8b9916)))) (q (q (q (ReplayFast.packedGroup 6 0x488c91590cc9e2f344c68b8d1b18e23bf467681ef1e2e1e928cfc7270f613b9677281e322293aa60168ea9233d49d693a87a6a35f344c68b9342a723272c9c84c4f93a627544e58c4f276d47b61d387b69f1b195c3685347a6ba4d1c886502d9a5634a476751438a92450c81652199a26344475d858c9dcb3b9471d4d31a0b634dc69892191d7541268c79146a5c73bfc5274e839d063bfc98192e30f6d36ae4e989f2a5c74b8c1d48daaa5c74b8c94f84e50f3a1ec42bb90491de632847c680f91f9a3bdc8f68d69235e37d43d6865723ce41527c6d29f25c6139c2bb90491de60ea4834907d0f623e3407c90351cba49349bf4f8d87523bcc83492e309ca1e742b884db0aee13a48248f8ca6ff4dfc3dc4f8da0fa4a7c07c90351f1a01f49268fe91f2a3984236846b005a46dc3d7804b265d4b8e94f9049206a4b8c2d5852123261ec2971c3a91b554a5e27292969b571e8c7798dab25c641a427484e51f1a1e726d5ceff26054b8e779904920d24a7c07c903503661ec49718daa9f1b40d403e81af03553a0e3d087290f61412683290491de70af43db51439dfe164a81ec7a50a924ab481e9142a3274b8c8c94ead9b824e4c05453cb9d6e0af407c8f549c734c0c3d385b51c6e38e29dacedd2152299c52b9313275e4e7a981d303276a4f2c91c53b5a76a03e47569275249a3bca981c5b90f624d849da93030f423a0c3d292c30f4e3ab4747818701f246643d1871b272a1e743db87270f5e3e3403e92f5238548763d3929f0f6d3e3698187a11f1a48742748e830f4a1c9c3d793b522963eac94191c31b1a0fa415e8e550f5a0c7c6e8532fa4064cba97ac3df07d21e743d6811725ea47ba8b8d17122ea3e945814e839d064ed4961923324093a0e7418fe518f61eda919d3b524661ee48bb83a10f6d45de3db8c7d1fc245dc87885b3279648e2878d1770f62480c9b093030f4231f40c38e831fc248cc3dc87270f5e1c6c9da93cb24724e543ce8f8d1fd643c403993110a360af41f48dd10f5a0c7c110831925ea4072988c7af20ca1c2498887ad24c63cda878d3950f3a045c3d790f1238545de63e8fe124661ee49da87a301f23f32741ce8322ee4f2c91c5177a55a1e8c74187a70b724e4c9da8ead0efe47f48bb935d22153a0e71b87b10f6e16d4699879d190a3a0c38d92d9268a4dec3dc92691ce600b492292350f5a139c9418dd31aba195c6f690ef0b1a1a2c75d52698b6a4ed49348dc1194545de8b985c90b194ed69da87a70b6a38dc71c53b5a76a3f8471b87b718f645dc3d28e832466328c82d904318523aea8bbd3b50b6a1edc63d93030f4234cc3ce8e371fc24d843bf936f1f3e416c821815525721ec439386571f1a43f43d791770f59328e65190e6a76b1edc9da93cb272648e2614cc291d063bac7d593cb1a821b54833931d1d0a3cbc3d18e7d0a92353c8234d419f5634ac6948d410f4639f42a48d4f1cca44ca6a0ceeb27963502614ceeb279616ac3d191fd185235029dad3cb276a16e491c53b5a76a1ee498187a1253e3bac9b093cb0efe378c91c8cf7243e36dc8b98cc51e061b4436a864119a633bc68587af0f621c8491d87470e961eb479e93172232452c0c28ef51c8e170c6be90590f7a11e4660851a9deb1e843d787ad262e1ee43d28ef51caa4a8c0ac8d1e9e07487c8b9918f0d1a1a5c34993430f5a48343d2917d03d23c0c8ac8f4102c64a8c72a8e9d0f5d378e9da87b926063eac9e5877f1a6616346f18f7924723d7c90f868d0d2645cc9a1920d1e853d7e91c8cf7243e45cc3688f411a7a17246628cd31ebe462c66653b5a6063bac7d593cb0efe4ed491c8cf7243e45cc66285b920be4874699858d207e4a0c7a08ce50f624ecc8f18fb723aa196c8698ccd231237ea82fccf7243e45cc662875f0f424a7c82f918f0d2e3edc3d68ce519be352c979868d243e45cc349920d19ee1e949b087a108ee3954892919d0f464a543d84d4b8d2e1eb48c791b90f4632ac90187b0a0bf36dc90f875f0f4a1e8494f93610da21b5432086b90f061e1435b87af0f6248ec3a587ad1e7a4c5c8a5932102ba36346bc905f20b235f66f08d7c9dd73eac9e593030f421edc77592390b721edc3d893030f420e8c3dc93cb1f561dfc77592390e4e1ebc9da8d4b243e415c95f9173253e4a9c847879d07be438436884790e96419c98d8518a1c31e747db8ce521c1423e3d8923b0f5a1e843d79317243e0e8c3dc875f0f4a1c849b0908f022e3fac100820926424a8c6c68d791c7e3dd436986d123c61e043c28693241e403271fc7af0442045c9b08df3204a1d2c71f914d1c5e321c70952a78f6248ec3d693b51a964c0c3d0921f257e1dfc3af87a526c23eac90e8d3326de4674941879d1b1a4a9a775c3a30f724a7c3d893611fc216d463d8e371dd6083c9b7879d1e7e33549238f9a9a97487c6a54cf79cea33dc91c53038e521ec27f2d3cb247149be93793130f45381e7038fe498fb1e9c2da92a4a0673b9c81985909c5b1ca43d84cfb8f4e38dc71c4f8187461e9c71b8e38a4bf3f1c92f4ceda6ba3e629d0c5491dfe4e82997c51b265e43c2781cf030f4d3dee64b90f29da742c47698e2b14b6429c852939f14ae42a47bd526b87461ee42f1926a9faf2e6c5cc82f924a61ee2650cc7b0f6d39fe28283db0a3547d61d29220a71f) (ReplayFast.packedGroup 6 0x36e48578e450f4a4aec7c785e90bce1d3c27492c920661e742b990e91cea1c6c81091f71aa14a4667d8e3b253e43747c087b90756083c8578db91c6e3f849488ead1cea439c684872b2335437667d8db9215e39143d28fe123821ebc71d8ddf215e451c891872926c24372715cfd7216245bc85591711c56296c76e909b24d93b067608e389f1b3cb47c64e698f4a1ee4734875f19cd37de6fb91811bf9339e68c8ce6a14342848454fc79c42387452f8edf214e29a452d8fc7212626f46d54e43a58a1e8c0f192209a0743f4618cc311a054d9e3d7903705ba4d9a78bc50709fa1ef275ac2211d69447e61c8e86a047408c3d84c7d9ece39c2808c727232637d4808851aa453405497387b924523c127f0cfe118f9474e3d68b0b23a5316e9c98c5a9c2b4c4c70a87a29943328488f87a69db34ca476c4f89a02e39c26b1c7b71ac63b043d38f8926ba3c5c3d687b11c861e941d38c71197a1ee48c18551276635e27c4ce430f4a3e2478b87ad0f6e358c76087a7074e467c3d78d891a26345c9cc8f2b0f3a4f2c6c390df0f7234dc1a487b11ffe4582721cf170f5a1edc6b18ec10f4e0e9c0f1919926ba40d46c387b921be0d241bb8e429e2f1edc15f8f1723ce1e846b1919f0f5e0cf46898d171cf241bc27484e5230e452c3d8879d1b8237d490591730f4a34e49518d24a0df41bc016879d187234f2837cf170f6e358c76087a71b12344c68b906f260e03e40f1936d24161e92837c7b7057e41bc69e87b71ac6467c3d78d891b8230e40568eb70f3934f669e8f170f6e358c76087a7074e479c3d08d131a2e482c8b987a5241a4abc0f18f832546456a837cd3d1e2e1edc6b18ec10f4e0e9c8f387a11a26345c68d9393273245cc3d2920d03c63e0c8ad92a320dd34f68cf87af0f6e358c76087a7074e0afc2dc8d890f6234f43ce802d1d6e02b48ca8f449a7b358c76087a70b5616e478b8d131a2e30e4795920b1a7a48347868d390f4a078c81a86d521be496c34f917f1f0a409c7b24f859ac61edc76087a70f4a078c15f83a723ce1e847c283771efd3d963dc8e811f521d047b250279ac61edc76087a7074e371278bc7b723ce1e846b18ec10f4e4a7c1d38d891a26346c9ae8c71197a46643dc8f17243e457493e87b10f4a39ac83e8ea91f121dac7be82bf0f3a3af4813912f229e1cfc3a090171e963de466787bd2446147c2838f4d1e114e669c9921f268530be6898d17015a02ac6e0935d268539e66db804b1cf24afa6b1cd630f4e16d467d4d6397f21edc8f389ff0f42358c3d291f3212a30bc5488c07233e2ce43d7939922f6385c68d8d1320064a7c4e58e2113e2424c53090b321460eac1d18e390f622e943dc91fb25c61d3c38d8e6b0eba296c61390a7137a42744e9909f13da4e7c52b90a9213636648b88d9726ba38dc90f8eed1582245c0c58185200e4c4c61e8d751c4a4e449db90b7273a2c0469d9097219244bc590932504b609945348fed0b56470c7d38c2b0e8e36926cbcd631522479c4ff87a10f4a47cc84a8c2f273245ec70b87b7253e272c71089f12126298485990a31c724b8c52d90a7213a427c3a787b10e36309c4de89d313da4e7c52b90a9213636648b883a30f720eac9b0875d1a26346c7358c0717f247ec5d2919f1672400c8ea8d872056463c3d68747261a3e9c7d48a6920fa42f488890b7063e365c90d8fe115824e7469d938522e64e4c6ca50a38f6e358c3d281e31f324d743d893070f6e344c68d93ad20fa0d243dc875d2145358e3db8d630b6a33ec7c48c8d1ac638dc795879d26c2439c71c85730e9e16d4952919f0f5e479c3d08ddf0eca344c68d92f720de3e7c88c811d18aa391c64e8dd70bae075472452f7a3ce1e8494f8c8d1ac60e8c10787b10f72176c97b4d63991a1d947c491e70f4e358c9ae8e011dae3cac9c98db70f3a38e43a7857326c248b41048f9f247232c40ea904122a148b66898d1b0f624eb483e83490f72428e73592772055358e65e8d630f7132f63d383a303de49d26b1ce3925c6479c4ff874f0eca3e246898d1b191a39ac8978d63184e1e843d3929f139632f490f891726264ebc9cf8a57273249f4560917b1c2e388470e8a5f185e26f44e989f325e2296c85390a521562fe45d28c07233e2ce48018d890f6247ec97b85f30be217b45348edd2142428c845900722e230f4712939b164218f431f87bd217a38149ce8eab16022cc49168ea90f3a13941eb92dd1af24b64282851ea5bb13942a892dd24f132f67c48e011e56437c6e0939319794b7697191e713fe4e648bd8e17137a274c3a78d45274627b49cf8a57217a388470e8a5f185e27cc9788a5b214e42948558edd2142422c8b887a12146401c61e8e25160a3bfc5d28f891a36344c8018d890a5e33fc2e08a8f275242dc9db939d1f723aac5808e0d25522cc47738f2b0b7249f4754922ca5ef1d947c48d131a3639ac8978d631c721d3c6c492f725ba3df47f9918f1af24a0c3a387450bae30b46908cf9244a487c28f879d1ce63e42646cd13191a1e9c07c83ab1f9a49d477987b903c649348348deb230532363b28d131a3616d464687b90bb6421c7b38e6b1c6e493c1d58dc50db53ae60cc81331d71361e6898d1b1b0d39761759156a3cf1ca43d850cda32a35b29b1d363256d3bb63d3935d243e3bb488b522b9e16)) (q (ReplayFast.packedGroup 6 0x38ea84ccbf9213138266dc8e08a11336e48445019a03238ea6e7cdcf1c753bf677e8e3aa2cf33ec8b34ef799f63bda65bc1e91c7533460c58e3a9a1f061471d50f381ee38ea787c0ef1c75458e07c8e3a9dcb03e471d50ab83c638ea6c8c1ed1c75395e0f78e3aa22f33ec88b533d99f6445282ec39f1c75443667d910ca2d3061c71d510b99f6442a757cd851d5d325e71d8c971eae46943d6918f23da45a43d081871b9e3e8c3d84c97992e05348f6905ca1b3436438f92d8992f47b482e87b123da471464b906920fa051c99e93611cad4cf671d8cfb267a1ee48f68d91221a4d7485587ad1b0e3b9432b9065222a49348b1873f0e821e8c2a68d211e1e3c7a798d21f23c531f663e8e3a9b2333ec7474c419a22346432b92eaa1eb0d3c3db4d07868a1eda6c7c2b10f6d39fe71d83a30f6d471618d87b6992f0c843db516586921eda7c6c31f0f6d385e18c87b6a1570c943db4fcb9f9638ea8f6d1ed1c75463615b87b6a34b0afc3db53ab98724eaa6e6cdcd0a453a5e74b91a4a39347243dc53a1a74246327f8d3291fe13ec668a8fb0a3a3416c8e84ffb97f23fea852cdb9214a42aa859cdb9216642aa76acdb91daa42aa8b7cdb922de42aa707ce0f1c2d45ee8bd8e16a14336e485050319b7240c29d8cdb927614e966dc93a49b0f361c7c650559b824e4c0564ea39d461b4a66ed18f1de61b5a745ccfb1c7641a48c792310f5a1e8c2d587b10cae4eb436c935d24ea07a469887a5209e450c74584db19ba35646bc504f99f638ec3d185ab0f62413c3d28e5b26ba49d490191b29cb7195c8958e5aa09f38ec32b87a303d23bf490191732256437c7ba904ea5731ec432b8709218e37042d592b9238241549b087af22ca325c99052b98f62195c2a4904320b616ac7d190df1eea4ae4796901f1e0e47143578e7f2406363a73fc7b10e12136c6bc8e711cfe41541f38d069b1f1c242904e7d8f4630e43ce84e9022e4b2473e8d8f207147be67d879d005a459c8e087af23de088402592c902da43d41bf8c411b2248e26a1cc390f3a00b482d8dc120ca1e8c2d585491a8644cc23092731e62089487984e90a41350e90187b0a6d733ec71d87b10f4616ac9b5935d24ea480c8d9536b8f624abc83287a30b5645cc95f936b2286139c26d8d790f4615243d885ab1a86140496891330bd6343c8e18cd1196e3c12905ce3b0f4616ac8a184db22e615249818d790ea2140490591331a5636c261ad36123394dae71d92bf1b6e45cc9ba87a503d239548e087af26d630d47488ecf06ee4d947579158a6d738ec3d281e9070203348ac4ecf9c761e940f485911d220ddc9ad503d9c7649340f4903d1d9d3d5667d8e3b0f4616ac7798e8301f249d492681e91d9e46cc3d2859b251e4aac3ce8f5526d6398c75d8d6f0ea24b82939d05b08c202349398f009cef13842d58e769f87361c7e14ce98f621edc83e8ce920d237146e590fd1ce1372e15e8dca9bff38ec3d88187271a49343a790690ea241f41c98e6903c63f4c6ff87a29a8f38ec67d9275249a3bcc83487b10726472426d8d470ea241f43db929f1cd2390c71d52fda6524bf27e1c6b31e01344e68b8d131ac63f0c3d14c838e521ec28abc7b722ae4d743db82b120d2320c90f8f54a2af35b417582b722ad4dd69ba87b6a39f473c3d84f17936a3c5c4d94c3b9c761edc1d3831f255d4986918913d24c14f1e9e393989ddf172c8a04dbd9c760ea47b382e704fe0aec36d86bb0605388e618879c9aef416c82192eaa40348046b64cb98a4214646688cb9245130d62728c35230d40ae67d8e3b0f6e40ac1d38d77067a3a3c711924d23361de46de8eff267a3b943d187511f6239ac8ea8dc51d0140ae67d8e3b1aee190c8158eef1876459c88a81e319f638ec3d19115249a1d4477f8ce10d661ab476893612609338671d874f0ea24e246e28ce11d0130ee71d87b70ea21d3c77787a5187637249a186b32712463c6e293490f621e8c38d90089b9338ec3a890430ae63724735935327121e8c8c790ca987738ec3d2853b0ebe3bfc3a8874f1dde30ec82185731b9239ac9a98ebd22a24e243d1929d1aca37146b180f9258e3ea47968cd325f6343261dce3b0ebe4d0c61d86b3271237147ae8fa89ddf33ec71d935d042140ae67d8eed1c761edc3d883ab07461d3c3a88eff253e40ac97d8eef0f3a3c646814eef9c761ec41d583a309ca3b9c7958ce51cd6475477792771ade358c9b4527799f64f1c69492391ffa49da97dc7a50ebe1d1c97d85ed0f46358c7808d1925ad340e6db902b0f6e1ec432b87ad1a060c649a0502b9c761edc3d883ab0ea23bfc8158f75185a3aec8b98ce51f1216426bbc7af0e4e1ec2963ccfb1c761edc3a78751258e347407c92751aee38ec926906920fa0e4c68081e30f4639048ff91450f6134767ba86d10da634743568f00a58f463c15e86d0a60b13a427284e126093f0e3d285ed1f8544f671d87b707460d249184e918f6238ec3db929f26061d3c1d18e91227a0d24290871b258d36e667d8ac09c771e9c67dc5b519f61ec2622c7a5152247cc6224cfb8f6e33ec71d8db91fc2437493587290f461c9c3d7929120ca1c2461b87ad1d823f2474e93589d8333ec71d929f21ba49ac3d18ec125864a4461b834f0e121eb463d8e3707563e043dc87270f5e377c7f0820f0e52) (ReplayFast.packedGroup 6 0x41f464f916926d6447c39387aea1b71ca43d85367a6ce1ca43d853678f5a4d9c70d91a521b61e7462b87a12402327c89a923124ea0e4c92691c10f5e44348e48e86a21b48048868c5d2462386c64f91a526f230ac635903718a206cc1be8df69d0f48043d89275255e41948b491930a3d47263d884dd09d61dec8e453678f5a1ec4393920118ae1dec9ae8e830f6248c483e87af26ce3a1c36987470f353a1e90087b10e421e847438c570ef63a0c9578f8d20ca48c483e8c9f22d21ab435986b9247a4adc88e902109ca48ac7da916526d54d9e3d78e830f624d749dd9367249a315c9b292010ef64d843d092af1f1a48c483e8c9f1f523d8c8b29375206e1e8c6b685ed1b5a3e2c72987a4a6cf48043d887210e36315c3be87a1249a4abc8328e8326ba4eec738865b0f5e4d94743877b26c23e3c7c6923120fa327c8b486ad0f1a1acc35f923d256e415c9b3902f240e35c49a187a524e2069499053439e564d0c91490d307ae32841de851ea40f1e849008dad240e43348f2502f8f5e1e8482b8f8d071240bc79c8caf1c0e35c48698109268641c262bceff26054eee3a393baa5fb1e7427192fca40347b477f8e38a4ef1ee468c8d111eea1acc93b91d4a59b1ec496c92cca0ef1e8c83b91652401386e7208eff1c71328628284f51af1408e39487b0a2d31ec48b487290f42043481191ed1942386c8868c57249a312c7e7879d1aae01f401587af03563a946db8ddb22363a5c6f78ca9066a0ce462491c51b3e443c6838c5e9f9f3f3c9b150239dfe38e28b4d1692045451e9ae93ac9b4338341dc8da0a6a71e948c2855d26a5316e3d891a520d2316c8a385b9272640fc733913d21a24882733cc5b1cce35548a391a520d241f49bf8ee524e94dfe3d18e410b724e4c81f924d207a4dfc9678f950ade4c0a868d24d21a242ac8e391c8a28f3a0c62dcc5b0d261a349cc87b1272646948a38f8d18b6448c807938d0f4a487c95f85b90e521e8472a9361233a11dc28c4c5b8b724e4c720921f18b61e9463791a51c721b543a891d527321ec43dc8d2f2196482a62dd1a5201e390490f939318b645cc6db8cc520d21ec483e8e390daa49548eb87510da234e467787af1b6637cc23c83df20b21e746f08dcd0ade461c7d680a11e0931d690f8c752281390672087b09f671eb470b8fb31e9139067208fd3243e463c8d287ad0cae1b42720d1ed228e448c72091af1c5a1e828d7d1ed235e1e9488580a501424cf464b8e3b252e16e49c9921f26c2397c3ce87a5257e36dc7f881631ef639527f8cdb7233a452c08b92c90b223de49384e5fa726397c0b787ad1fe24afa720d1ed20d241f489191af0f4a325c71d92970f3a16e49c98fd3243e4d8492690ab196e39043dc8ea7272a4f143d68e2b1caa4d547cf87af1d0e4afc8158de4a72b38b43d04ea79fa646bc3d28cb70f7216e485591ed20d241f49268e411c76487c9aa87af278a1eb461d8ea71c5a1e82753d1af0f4a325c94b879d1d0e38b48d787a523da448c72a804b196e1ee42dc9361229613a46ff8ea69fa73f4c71687a09fa746bc3d290350f62325c85587a30b6647b47ab9069271a3f4c9ca90110f3946ae7c691aaa35f46bc7418d8909d21df47884d89a3da36248a3906522c61e8488291af26c244643d89169252e16e43ce90112069362677991aea20b36dc9c99104a35f1ec48d78d8923da31a490f919526ea363c05180a10f461ee48348f6b0ebe41f463f901b1f7a4f148f187331d663a626c4d1ed18d2487c62d8c6f1b6e1ec471d8d89252e1e747a291ae9b1347046c451af98d247b43d88e3b243e4e4c8b992e7202a31bc8d78fb718b636dc2dc91c124761ebc3d686d123ae461c32d932d1bc24b3a6c4d361243e36247db9366a20b487c8824c69a2c631a29b3d3671be61b42634d21f23da4d843d08c6922d24d1c8828db7233644648288111020e05846cf93a10f4530ee61d87aca2c71ca43d853479c5a47b499e934726c21e849c991631cae1e8c9d0919b2209458e8f6933d221a4d1c3d093930f72458c3d685b926c21d7c92691051b6e41440e5913b1e623eec3d88e831e3a4dba798d3610f424e4c8f69347220a466c8b9923120fa16e43dc875f0f623cc471d864f250a32e28b1d1631eee45ca8b1d16320c21b42798d39323da4d1c798918522e536c69268cb71ad138ee8328709255e1eb2715d1ed1f1a4aba794cf451e51436686c87b0a12f3b947ab80a8a16b42d49ce90969b7336e47155011a02238ea67dce3b19f60842698cd311c7549d667d9274a05b40b471d5193a32638ea8ccccfb2331487667d921ca6074c0c71d4eeb9dd638ea776ccfb1dd93a0e7418e3a9da736e4769538f9b724e3a676cced1c7547d68fa8e3aa22b33ec88a5221a44238ea8fed1fd1c7531ce6398e3a9c6336e47184d579aae38ea9c4d3891c7540d681a8e3a9b5336e46d44e1b99f6386a7cccf991c754aae9558e3aa0c736e48314e8f99f63a3a880d1011c753dae7b58e3a9e273c4c71d539b9b724e6a992cdb9264941ce6dc90729a5733ec8cc4fd39fa638ea9cecdb927394ea66dc93a8a3f72fe48fd53979b724e5a713cdb91c4d3d9e7b38e3aa36746cc71d4f0599f646626e3ccfb1b8d31c66388e3aa0ef41dc71d4c5798ae38ea926d24d1c7548e667d9238a1a3434471d50cba196))) (q (q (ReplayFast.packedGroup 6 0x1e844de89d313e64bc472793b5214245c43938b390f5e4d8432b8e391a3a4d748808c0723f61c249298ba51b0a358c9898d7725d631046ba91851d8a48fc69091f32472445c9c881d303aa343c66893b1186a452c73892cd258a4cfc6c18da10f3a329608e8ca49a43358c6c290691f964a3c8f687b90f623104762865725d646142a98f612476245c88e93131aea272c8bd872913fe3f1c7108e1d25fe42c48ae871b184e1e844de89d313e64bc472793b5214245c471c8d1d24fa4d746908c0723f61d7c9298ba518ce2a3c9a98ce722a24e9453485f1198e34fc5828c3d1b6a3fbc7028d4515fe4e749c790051d524224841908d1db6430a834d0690efa41a46c2928f0f724c04735875f223a4d84796935d1dfa31c47be87b10e8a405c8c987211fe6147c970918d22d53cb68348d85251e1ee49808e6b0ebe4e2486f8f2d05ca40d468981cf07154c063be9326a0d34a3c6c2918d20d241f498087a31ac6493c68d935d24ea49348558d00a49f4a3c3dc875f249e39ac796924d1dfa4e22980d07d251e1ee471c874f0ebe4c042d585ed1cd63ef48218d270f614a3e94787b09a37346468d8f00a51f4a3c3be9218a51f4a3c73f8eff1cae46cc93a935d22de41f490551b39dfe39fc72b87a3251e16ac8148d790a0246cc83e8e8a9caf39fc72b9165228e49d2947d28f0e521e82947ce7f1dfe4a3c3d18e57227a432c93a87ad231e4d747d1528fa43215cc73f8eff251e1e743a787270f5e012c955927526ba45bc83e8d0722ca4a147d190491cfa487495c4e7da43239fc77f85730e9e4aac93a935d1f4641240a38e7ca50b4e4c6e08e7f26ea4a3c3ce87ad234a00b494292af1a8602b2955d05b1cae4aac6984d5f9abe39c290cd2191e821eba90cd219251e1e7477f90db214a1e8c2d591790a923a549568e770f421ec485f8e39223a139c2748dc1190a012c72e92d50f5a1c247388e891b62357c77e91c31cca1b447399133231e30bc04b9272a4334a3c3ce8eff21b642943d185ab22f2152474a8e770f421ec485f84e724323aec6988efd1ee942fe32b86550f5a1ebc01690be9a633aec3d185ab249a32dc698902d1a6a39946b592b10da9436e82e8eea9c37195c6bb50a59cae442c89e935d1ac64c9c3d68f2d0f623e8c77fcee51dfd3d5662d87ac9dff3bcc86587a30b563f2c834927520fa3bfc7aa503d9f963b9493a528fa51e1e8c72b8e7f207a4d7493a503d8f624a3c3d191651cfe45be8348ef32759313e627916e9b6b313c6da5091989e42426dccc4f1b713bfe77f903c9f8f313c7e352df9dfe4b7a858d0b1214931166278c44a16742c485953b5989e4ed290cceff24314e466279390a2f33bfc8bc4ed3989e3b4a69fcc4f1a7d4e3e627938e9f633bfc7d84e31989e38c26d4cc4f1b51376677f8dd8a5c33bfc9705063989e418a909ceff24254e6e627939a9c0b313c7025325989e4c9281fceff207d41ce6279072a0773bfc81d50bb989e42ea9d4cc4f27514e5e62793969c4f313c7134c859dfe3212956ceff255940a677f9028a51f3bfc94751eb9dfe47aa846cc4f211938266278e089a4f3bfc6934d339dfe34ca773ceff1dcd3b4677f8ed09dab3bfc2c54e959dfe163a79dcc4f14ad393e6278a5aa5ff313c52f51319dfe161a995d18f234a4caa88ed21d22394c9e77f9043264d44763d087290f6139768c68e5c9cef3bfc73b515d8e9e4c0a858d0b1189f3bfc5274c819902313c3d14fa185ba3e8285ac7290f613b3636287831ce132965348ca51d9a42d299fd33f22ba49f4915911d1f5e44c2714d39f1c5227fc97f8e4f13c63cec74a516fa16245bc76a9091152136d63d289cb2746309c9c893b72751450e2728c39228542467b0917b214e3f1c52f89ff212236d277fceff1c721dec70d879d09ca436c8b48ef918f21ec277cd0db1c363be43d792fd067a48043d191951fea1ee483b8375206d3fd63ce8c391fea4adc8108f2b198a13941f08e8322d21ec438486571b0e39c46908ce3245635348094ff58f3a139461c83e1240245a49ae8c711dfa1ec43848c791fea147c3d1856d1cae34ac89d87b91d7a438c9d98f4f26764cda97ece1b0f3a139461c90db07c23bfc90091690f424bf48e593290c364d746388efd24fa440c8988ccb1a9244247ea85ab19fe1e8c86b8d7323fa395c695851f196a356c3bd8d052369386e70d8eff1c71386e70d807d21b648048b48ffd0f621c2432b90c70f42045c0d59081067a3fac81b838b1ce20bac3bd90e526ba31c477e91571886070c0c78e730f4635a465650e58f621c8438d8e8321b6195c3848e7121ca48049d6907d1b8e1ee49dd9299031a4b426e3ce8321b61ec47d1918f24024eb483e916926ea432c83b904f0b024b12840c7b10e4e1eba7fecffd218e1e827fec7b11d06436c32b807d022e06ac9008ffd0f4a07140e88efd209a4d846db853b22953ff686d807d022e06ac8728ffd03a642046e387b8a0ef1e8c72b9076a28716ac8a14dc79ffa3a0c86d92011b8e3a0c32b870922d244ac7838e5b21be3dd478085810af61aac6b186af0a4214643d183e71f89371e9ae8efd1b8e0e3c74550819d06195c77f92011a2635dc9b08e5b18e244ec67393b31e5a42049768d4d0a6e47746d18fd8a1b73a0c86d87a124021eb491893670f7245943d892af1f1a) (ReplayFast.packedGroup 6 0x40f49dd501fa3421e8c959928f0f7239ac80f91ed18ea1e24673919926ba346a63ad01f23da1ec494787b9256638ec7358d1b0d8a39c280fd28f223a3d848bd89cb1c424acc68b926f0f721acc80f8c75122e35d47658c8113e6468453492f11c9e313c8488edd214245c473587a321621eb43d89253161a301c393872922ba47ec38d87af16721e844ff8ec51e02309c70e935d24fa1b249db92ff174a33c47698f3b1646492485e8cc91d524ec47029083187a4e745808eab200a38cc6d48af715ea27949d186311ab234128d0cd17251e1ee43d892b30a9216ac2f693c323421acc80f8ed10bae359494151a1a51e16ac68b87b90f624acc7d391a1202e3b4268bd327251e1ee43d892b321621eb468b8d630d5a4e643d18549228616ac7d391a50f3a405c0168efb0152425c9ae87471a394c9e94787b90f624acc9938e6b2606358c3d185490b563e9c80b8e94a6074c0c8f690b10f5a42d483e9230a16b4a3c3dc92b3264e39ac3d8930323da42d485887ad234a35bc8d087a323723a049268f1318e240f46878cd1226a3f0c3ce802d1b0a41547ba91d51be6195463987af05d63e826c2d2e10b7a45ca7e1cc3925c216f48b950b5a16a1e82959d2b30f421ca43d852b38f624a3c88e89cb1ec245ec71090b10f5a4acc48b905b0ea24b842a487a3262635d47658c8113e64bc4727909114d23b7485085511f8636145868e0b0f7246c439393030e522ce44ff871b0e4235e496c8c271e164edc6788f3b217a4ec47028c3d273a3aac59890c124a6402c7eb91a51c562f7c86a93231b3640047fd90c31b3a423463e8ba518564d748b985bd248636fc8448af71b2530ae85887ad223a3aa493a8c2b0f3a464c272851e9faf1d4494787b90e4e1ebc924930305ba3f5c59c911d13963d848bd8e2121621eb4959891720b64b842a487a3262635d47658c8113e64bc4727909114d23b74850871b0e42309c9db8cf11e7642f49d88c3d0e5227fc702939d1d562cc48608b010aa23c2c8d88fc31c16402c8d28e2b17be4c8c6cd90011ff6430c6ce908d215a45046388f7d19e71b1496650ada51e416c3a892e11f8642c43d687b90b7a490c7be90890d7642b45d28ee519e5402e94787b90f6242c43d692b31c56469488e8f6122f6272c710891720b64b842a487a3262635d47658c8113e629a49788e4f189e424476e90a122e215447e18b0d20163d2480a8f0b0e8e43644ff939f1e7642f49d88eef26ba33b46e78efd19b62a3c6878cd11b224d5485b87af167235349ce92e921a61b349844eefa51e1ee482d92e10aa243644ff90b10f5a4acc71591a50a921e8c7e192bf1b6e3bbc7728e8f1a1e334477493550f5e09fc17392371e8e09240554eefa0b64b848b985c713ca3bbc54786d1270a1b4a80ad065251e3f0c80a8c71269e3df280ad065251e1ee482d92e10a923bbc95f9173151e405497385c70b7a27947be86b70a7627fc738928f0f72494c85892b30f464c4c53489171b0a44744e5865b1ece3c5c5d290729e931ec485887ad234a4a3c82d92e10aa23f0c7a4907d1a2a34467e1905b0f7231c47408fb50d823c2c6a690d29a2b42c43d6928f20b64b848d28fc31e9241f43dc87b11c56154468a8eef22e62a3c2e385bd13ca3a047da8f0b1a2227fc9d593850da247447728dbd0f5d4e167b090b12566245c947911d20b64b842a487a3262635d48bd9391216e4e7453489cb1c423b2c64089f325e2393c76e93a50f72494c6279091214245c46c286c3174a41cc3919384a7571afc61893ab0f393446688928f0f72436476c8e229f871d448f68e38a56739043a88e38a16342c49ae8ee525664a3c3dc87511f86437a959d0b11dca4d7494787b9264e361c3d84fa18f5e3e8486a5385a70a4aca858d0b11c8238e494790b10b72320c3d09393207e1ee43af8751278e3f2c6a353c7a51e4f1c3dc51e59f9631043d850b1a1621e8439487b0a16342c439487b0a16327fc85891e51ac64a3c3dc8e3925da40d43d8924d27661c2438d8721251e44749418ef3264e4b143dc8d730aa24b8482d916b1cd6147c3af93c8a5db4a3c3d88709264e1ee432b93b31c36357c97692e11a9a15446b950b1a58a4a3c3dc8751216249d4674924d1cd142c63a78751251e1ee43af911d13963d848bd8e21122e47949898d751d9632044f992f11c9e42449628a8f2062387497f90b122e2358c8348e0b1f9647b45d287b1180e494c32b909923f64bac38d8d810aa646149a98c2722a229a49d793b7276a34fc7028db9274a4e746b690d5160a3aac8c88d8f01564ea412691d2a58b4a3c88e89cb1ec245ec710891723ca4c4c6ba8ecb190227cc9788e4f2122358c3dc90ab258a47cc93a903d222e43ec4f68ba50f62343c66892ff24a6195c9d987091c3642c48f693611c52357c7388e5b180e48e4775915d2046310479d8c27250640e43a891c11af247ec0e981d513fe35bc80f90a921761ebc59c8d83267e48fc85093b10f3a36848a5917119494b1664187a0a3cb1e8c2d5854923ca139c3a78e94a3cb47943d887090cae357a8f2d28f223a1e8c3dc91e50eaa4a0c9625069a51e44743dc90690f621c248f6915d0e3648ec3d191e50eaa4a0291dd28f223a272c7b0917b20d21ec47e587b923da1ca44ff8fc71c42387497f90b12476245c8ae871b184e)) (q (ReplayFast.packedGroup 6 0x44c46e08c392086361c3d68e3b193e4dd48d2906b23de4152898d01f1a3232dc81a87b12262139c82593b31875412e3d8904b264144c674091309a33407c68c8e2b0f5a362c3d891ed223a4ecc81a8f57264e49348558ef11af14ece80f8e810cae47b488e8e3b276639c46af901724fe1e8c676912b2425346680f87b123da447468c935d18e246647798ef126aa33ea779d01f1d0244748f68d1926ba46643d185ab0f623bcc8d287ad0cae412c3848ed5265639c495a8ecd1cd61e1c2798d1099f7407c8f68d1926ba466488e87b118e23bc467d906525b236ec3998d611f6933ee80f8e810f5e47b468c935d23321e8c2d58cfb25023ecc6ec5281a03e3a048f687b11a324d748cc87a30b5633ec8258dd89de31e8c2d584db1de1346668c87ad25024d8475287af1a661e8c8f68e41067a469478f92bf1872416c3ce91d518e646540168e5d05ba3ca2699ce81251e3a943d787b11a324c843d69281234a4d842d58d3322623a54883904d0f3a370482d8f79186200b40258e5d25823ac470b92c89d4b1ec468c87ad25024d84752532189b63ecc9aa87ae9f67407c3d684e50f3a00b427084e9234a47b419e804b1f664c82940d28109ca136c3ce93551be94a0680f911d206a42ac3d185ab249a47b43d89327234a3bc46bc4d19a03e1ec488e87091a3240d499390ab25021e8a68cd3610f6234646c3504ba02e1c2432b8e709a33346482590dea6c31ec49b08cdd18fa3a0489587090cae39c480b92129dab407c8cc87a31ce216ac80b8ed498fb3a0480f87b10e1240d463e90ab202e4b7c3d14cdda03e447438486572086416c6c38e6b19ba40d47728c7d22d642ac80b92a0a6c31eb48d293611dca40ec61c930ca077407c740903521561e8c2d587b1264e40ec6bc53619d024d84821917319ca4b829b0d3610f5a46946db87b1233a370461c905b0f3a30b40168655204a41543d782eb05ba3ad28ced01f23da46743d68f990b561e8c6968e551d024a3c80f90ab23da45cc970935f26b6456c80c91951d5e47528ced01f0f5a469427284db233a1e7472a802d26aa3ecc3d74f999d0244c276ace812086153476a4e818ea23a0439487b09d034a3c740901f1f32487c48b87a113fe47cc84a911d25fe272c85987b11bfe3f2c73f91ed174a1ee4603915d1dda494c8fd8d0f19a21c6c3bb8c27270227c48498e4f214e4ed481893a522e230f48e187a314d2358c9898e0f137a274c622939d1602401499293b71aea24c44978c8b018e479483151c38f721ec49ae85ab238639cc69390431d5a39ac9954d278b561ee43d88d27205233cc7d34dffa03e4d743d08ced19f649d43d1901f0f6232dc3dc911d1c7637fc8d287ad27664a027ccc7770f623e6439387ae9f331df480f8e811f321ee473f910b1dca4eb48b287a30b5641f45d290f31e1e38ec3a78fdd180e1ca484c871b24061e844ff91f322ce48745ef8d0f139614848e1920909d215bc26d857f1ce644cc8e79057209e444c6d984691b361eb4586925d1c2a4c6448b8e30a217407c65b92749f331c9c59c901f1f3232dc73f8e3b22163b949d68ea30722195c3be8f5524713e6680f8e81251e1d3c39487a123e627fc84a92ff216644744e592531f323f2c8f68ba5180e47ec9b0871b184e49dc9c08c8b13e245ec8498fc7137a393c81889d322e227b49cf8f3b21524e9461e8ff91ac64c4c7638ebb1ade45cc6728ce31da229a4622939d1602401499293b71f7235d470689170b723b9a768d01f0b563b4477384e9250646743ce8d8d276639548d587ac9ff344743d185ab1ff2470c3a585131f6230b27ccd11d1c763e6481e874f0e363fe62d58ff91cca15bc2bf90171956326c8b9503da03e44742d58e3b0e9e42ac81e93ad1f1e41f438d928124063fe48e18d4527861cdc894857f259a17dc7d38cbb22e6196c8f88e6a9f33407c74087290f42447471d874f139647cc4ff909525fe494c3d18a691ac64c4c8558f991dbe40f488a8f0f21e640c45d293ad1a1e43d43be8c070e3647ec613938113e2424c7278edd274a4abc3d68d87278a437c62086572766386c78f89170d72322c738928322e6389c7d7902124554abe740901f23e6425497f90b314d23b7c81891710f4642ac88a8d0f207a2e947cc90f31e1e4c4c88e89cb255e316c7c68917273649ec9748d7101223ae2740d28f1521407e3d2928fa51e1ee43af901ea61b1e740168eaca64f1ee4380873718f9407e947901f264e4d749868e81249a49d43d8928f0f72407c9868fa90e661cdc88e8f6122f6272c71092b31a2e49bc993921f122e35d47658c8113e6468453492f11c9e313c8488edd214245c49ae87a321621eb49298fcb23da2e9460387270e5245748fd8d790f5e2ce43d089ff184e4e8c9cd939124924ec47028ea9187a4e749548b011c124012986d28f223a3d848bd89cb1c424acc68b926f264e487c48b8d751d9632044f991a114d24bc47278c4f21223b7485091710f4642c43d691a5261a1ee43d89253161a41f491891111f9647b47c68ba5180e1c9c394915d24be47ec3d78b390f4227fc9db9397264649ec9c88d71276238146c1939d1af23aac70f5327a03e345c94792b3264e3ea49c48d291e014c9e993928f0f721ec49308fcb0e8e3472930d01f23421e8c94787b90f6242c43d69261249a) (q (ReplayFast.packedGroup 2 0x4d6c7408fb30e4e1eba740ce811d2947ae74087a323d6410c2a692e0a3d73a043d185ab23d6407c68c87b9196e1ec471c90350cae1c2477b935d20ba0ddc369912b1ce21c8474291269c733a0471c4d199d0238e468c8e410b561e8c80f8cb7206a395c3d84e41a03e34647208ef726ba32dc81a905d0f62) (ReplayFast.packedGroup 1 0x38b43d0901f1a321ee465b8e7f24ea4d7494791650f6247d49d6528fa03e4a3c68c87b90f4638e465b837720ba16ac3d891eb0f5a38ac8d2917d1caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12100200210000000102102000000000000110000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12100200210000000102102000000000000110000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12100200210000000102102000000000000110000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 116, 169, 176, 181, 188, 220, 225, 237, 248, 253, 256] 0x12100200210000000102102000000000000110000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
