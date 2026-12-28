import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xa213424845)) (.fork (leaf 0x12621441803) (leaf 0x153876))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xff5f725e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd75a7248)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13d8ca)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbed7623a)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x12a824)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x14f69728c)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb4561234)) (.fork (leaf 0x13623c4688b) (leaf 0x63e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d418)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdfdb836e)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f280)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x121892)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13a8c4)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf5de43c6)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14c868)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 11 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 4 2 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 45 4 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x14e23c44887) (leaf 0x188709610))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x105e04406)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdbdb024a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13466127c)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xc4d82302)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x138840)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf15db256)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x1576a754c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xba56d2d8)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134838)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe5dc4250)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x10a175) (leaf 0x145683286)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd2d9e244)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x129e4c276)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x16f6d729e)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ce38c33863)) (.fork (leaf 0x18a23444885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1035ff260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd95ab354)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13165b27a)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc1d7c23c)) (leaf 0x115197)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x118e2a26c)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15369f53c)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x11b886)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10ce12266)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe25bd24e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1428d4)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x122894)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x126e4648a)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf85e925a)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x168eca29a)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 11 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 14 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xb155b2b4)) (.fork (leaf 0x1922a444885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108609264)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x12681c)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13766727e)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x120890)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11fe3846e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf3de03be)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x15deb4294)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbc571238)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1358ba)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x129822)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x149e8c288)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd4da2342)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x12c6514a0)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xfc5f13e0)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x1766e52a2)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 31 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 3 4 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(inc h 56 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa34c2a853)) (.fork (leaf 0x14a23442883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1015fb260)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd85a9350)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13065927a)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x116e2626c)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xecdd23a2)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14785e)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb5d642c6)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1338b6)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe0dba372)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13e6754e8)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xce595242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x125e44486)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf75e725a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x165ec4298)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 1 5 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 33 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x119802)) (.fork (leaf 0x15222443885) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x106e0640a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdcdb224a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13f84e)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc758730c)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11ee36270)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf25dd3b8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10817b) (leaf 0x15aeae55a)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbb56f238)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe75c7250)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1448d8)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd3da0246)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13c848)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xfb5ef3dc)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x172ede2a0)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 3 2 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15229444885)) (.fork (leaf 0x3105209411021441004) (leaf 0x1847012aa))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x104e02262)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12589a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x132e5e27c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xc3d8023c)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11ae2e26e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf05d9256)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb85692d0)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10de14266)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe45c124e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd1d9c244)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x10915d) (leaf 0x128e4a276)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf95eb25a)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x16c6d129c)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 37 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 3 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb355f2bc)) (.fork (leaf 0x15226444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10960b414)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdedb636a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1408d0)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xcad8e240)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12263d272)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf4de23c2)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x14b8e6)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbdd742e6)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x113e2043e)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe9dcc252)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x105177) (leaf 0x14c69128a)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd5da4346)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x12d6534a4)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f8ae)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1528f4)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19a32c2684b)) (.fork (leaf 0x11a22442883) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1005f925e)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd7da834e)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbfd7823a)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x115623444)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xec5d1254)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x15069928c)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb4d622c2)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10ae0e41a)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xe05b9370)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13be704de)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xcd593242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x125643274)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12d8aa)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x164ec2298)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 4 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c2364688c9)) (.fork (leaf 0x14e25c47887) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xd214424845) (leaf 0x106605408)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdc5b124a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e6227c)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc6585308)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11de34270)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf1ddc256)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x10117b) (leaf 0x157ea854e)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11c888)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10fe18268)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe65c5250)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x146685286)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x123816)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a64d276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xfadee3da)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1706d929e)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(prev h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1021fc3c877)) (.fork (leaf 0x3105209411822042804) (leaf 0x15587a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x131832)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd9dac356)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e84c)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xc2d7e23c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1378be)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12b8a6)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb7d68236)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613266)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe35bf24e)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd0d9a244)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x10215d) (leaf 0x13b8c6)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf8dea25a)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e86c)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 11 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xb255d2b8)) (.fork (leaf 0x15226448889) (leaf 0x2b5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a412)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xde5b524c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13866927e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc9d8c240)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12163b272)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf45e13c0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x15eeb6294)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbcd722e2)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11361f43c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe8dca252)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1458da)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd55a3344)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfcdf23e2)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x106181) (leaf 0x1776e72a2)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 13 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 21 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(bitC h 63 0 2 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1b634c2d853)) (.fork (leaf 0x12a23444885) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1025fd260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd8daa352)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x11e80c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x117e2826c)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xeddd4254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x152e9e28e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb6d662ca)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10c611266)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12789e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcf597242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126645488)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1fe2043f85f) (leaf 0x14d8ea)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 46 4 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 7 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 33 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 63 [64, 47, 127] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb0559232)) (.fork (leaf 0x15224444885) (leaf 0x18c711620))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10760740c)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xdd5b324a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13666527e)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc8589310)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11f63746c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf35df258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x14a864)) (leaf 0x78070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbbd70238)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x111e1c268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe7dc8250)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x148e8a288)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd45a1340)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12be50278)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x173ee02a0)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 38 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 3 3 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 15 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13a25446885)) (.fork (leaf 0x11e22443883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x105603404)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdb5af24a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e6027c)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc458123c)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11be3026e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf0dda256)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x156ea6290)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb956b2d4)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x10e615266)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1288a0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x105175) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd259d244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12964b276)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12e82c)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14f86e)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 5 6 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11a884)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x2bd))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d280)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xcbd90240)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12363f272)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf55e33c4)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x161ebc296)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11d88a)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xba15429815) (leaf 0x114621440)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xeadce252)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x14d69328a)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd65a5348)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12de544a6)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x1b232463849)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x17a6ed2a4)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 50 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x19231c24847)) (.fork (leaf 0x14621441803) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd7da8248)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12f65727a)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbf57723a)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11562326a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x12a8a4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14fe9828c)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb45612c0)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10ae0e264)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe05b924c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13be70280)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xccd92242)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x124e42274)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12d82a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14c8e8)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 11 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 1 2 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x14e23c43883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd212423845) (leaf 0x106605262)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdbdb035e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc5d84306)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1388c0)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf15db3b4)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x157ea8290)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11c808)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10f617268)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe5dc4386)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x10c175) (leaf 0x145e84286)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd2d9e33a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x129e4c496)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x16fed829e)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d638c35863)) (.fork (leaf 0x18a29446885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e00260)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd9dac248)) (leaf 0x15229442825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b4b4)) (leaf 0x1e23bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xc257d23c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13783e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb7567236)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12422)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xe2dbe24e)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14167b284)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd0599244)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x13b846)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf85e93d0)) (leaf 0x1161bf)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1696cb29a)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 5 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 2 1 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 9 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xb1d5c2b6)) (.fork (leaf 0x15222442809) (leaf 0x2b3))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x108e0a264)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x12689c)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x137e6827e)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc958b240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x139842)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x15e6b5294)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbc5712e0)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11361f26a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1298a2)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14585a)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd55a3246)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12ce52278)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfcdf225c)) (leaf 0x1aa31442845)) (.fork (.fork (leaf 0x102181) (leaf 0x176ee62a2)) (leaf 0x17626c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 7 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ae34c2b853)) (.fork (leaf 0x18a29442883) (leaf 0x154878))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x101dfc260)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd8daa248)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1306594b0)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xc157b2f4)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11762726c)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1478de)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb65652c8)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x10be10266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12781e)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13ee764ea)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xced96242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x126645274)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14d86a)) (leaf 0x6a0940a805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 1 6 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x119882)) (.fork (leaf 0x15226444887) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x107607262)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xdcdb2362)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc7d8830e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11f637270)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10a17b) (leaf 0x15b6af55c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbb56f2dc)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe75c738c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x148689288)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd45a1246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13c8c8)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xfbdf025c)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1736df2a0)) (leaf 0x16e25c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 2 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x19231444885)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce12423807) (leaf 0x105603262)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdadae24a)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13365f27c)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc3d802fe)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b62f26e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf05d93b0)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1566a5290)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb8d6a2d2)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10de14426)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x128820)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x143856)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd1d9c336)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x10c15d) (leaf 0x128e4a492)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf95eb3d4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x16ced229c)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 2 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11a804)) (.fork (leaf 0x1922a444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c264)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdf5b724c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x139e6c280)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcb58f240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122e3e272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf55e3258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x1616bb296)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11d80a)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11462126a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xea5cd252)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14ce9228a)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd65a5246)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12de54278)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfddf425e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x179eec2a4)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 50 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 16 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc21742884d)) (.fork (leaf 0x12a22442883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd85a9248)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12fe584ae)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc057923a)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13683c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xecdd2254)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x150e9a28c)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb55632c4)) (leaf 0x3285509a11822c4100a)) (.fork (.fork (leaf 0xda14426845) (leaf 0x133836)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe0dba24c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13de744e6)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x125e44274)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1656c3298)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 4 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 1 4 (by decide))⟩,(low h 69 [70, 65, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 40 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23b4688cd)) (.fork (leaf 0x18e25c47887) (leaf 0x15787e))) (.fork (.fork (leaf 0xd216428849) (leaf 0x106e06262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xdc5b1360)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd219424829) (leaf 0x134e624c2)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc6d8630a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11e635270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf1ddc3b6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x102a03) (leaf 0x15a6ad558)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbad6e238)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619268)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe6dc6250)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x144858)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x123896)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12a64d498)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xfb5ef25c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x150870)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 48 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 3 1 (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x3105209411821441004) (leaf 0x1558fa))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1318b2)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12581a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13e8cc)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc357f2fc)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11a62d26e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xefdd8256)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a1540)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb8569236)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10d613424)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe3dc024e)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14267d284)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd159b244)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x10815d) (leaf 0x128649276)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf8dea3d2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x16bed029c)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 37 1 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 20 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1922a44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10960b264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdedb624c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x140850)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xca58d240)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x121e3c272)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf4de2258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x14b866)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbd5732e4)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x113e2026a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe95cb252)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14be9028a)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd5da4246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12d653278)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12f82e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x152874)) (leaf 0x10218420821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 44 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ca38c32863)) (.fork (leaf 0x14a23444885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x107145) (leaf 0x102dfe260)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd95ab248)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130e5a4b2)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11e88c)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11862926c)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11b806)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10c611420)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe1dbc24e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x142854)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x122814)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e46274)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1686c929a)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 14 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x15226444885) (leaf 0x158900))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1328b4)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xdd5b3364)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x136e6627e)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x120810)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11fe38270)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x14a8e4)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbbd702de)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13583a)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe7dc838e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14968b288)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd4da2246)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12c651278)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xfc5f125c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x151872)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x19a31446885)) (.fork (leaf 0x12e23c44887) (leaf 0x15687c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x105e04262)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdb5af35c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e604be)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xc4581300)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11c63126e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf0dda3b2)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1576a7290)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb9d6c2d6)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe55c3250)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x108175) (leaf 0x144e82286)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd259d338)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12964b494)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x12e8ac)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14f8ee)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 2 6 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb3d60234)) (.fork (leaf 0x110189) (leaf 0x2bf))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10a60d264)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdfdb824c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13ae6e280)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x121812)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a844)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf5de4258)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1021fc3d877) (leaf 0x1626bd296)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbe57523a)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xea15429845) (leaf 0x114e2226a)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xeb5cf252)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1468dc)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x124898)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13d84a)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x17aeee2a4)) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 1 1 (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 63 [64, 61, 59] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 28 6 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23fa6e7c95d12b624c43fa89329b9b36dc6dd8c4b1b6a25744ad89291256245c48c890b11ea372c44a88a7116e231c46b88cf11a2030c25d87989b97246448b895d12b6223444780c5097a1e626e2cdc71b8a25626e3c94b1b1a25326e2cdc51b7e370c4a38949126224cc6e388d911f2311c4948dc9922e1fc448c4c47988e243a6e3c9331262233c3f388d09b8736fc6e188de9b7f36fc6da88c89b7f36fc62588b89b7f36ec6df88a89b8b36dc6e24dbb9b6e36ec44b4db79b6e36e44414db79b6e37046d9886d10de218c4328855108220ec3e3883c9b8b37146dd8dbf1b8636d4625892f188e243c4968919122e225c45488b91192237c47c88d911b6233c46888c7116e229c44a888d111e031c2608798988f370c6db8db91b7636fc6258db519c2311c6de88dd10da23dc4418911112e23cc45488d9117223226e1cdc31b6a232a6e1cdc3189622ea6e1cdbf1b8622aa6dfcdbb1b7e226a6ddcdbb1b7222126ddcdb71b7621ca6dbcdc11b6e215a6e0c84f1b0e21426decdbd11fd37166e28db51896370c6df8db91b76244c48a88ff19c223dc62388dd119622ec455889b110a21c46dec8630fa22192623c8ff119e1f944684ce191fe23943f488e69b8b37146df8dc31b6a312c6dc8db711f623f447288e719c2221444d88ab1176232c46e88df119e232445c88a9112e220c623885710da02444314c47909e311c4284ce19b7636dc438887310ca215c67088509b8b37146da8c4b1b8636fc6dc8dbb1b6e36cc47088e3119e232c45d88ab1132226c446888510e221cc4318859001a20ec4204dbf9b7236fc4434db990f6362443e4dc59b6a37144664db5917e364c4604dc59896371445e4c4b915e362c4584dc59b8637144564dc39b8636fc44e889f111a221c43d8c4b10f937166e28dc3114137166e28db5111537166e28db910f137166e28dbd10c137166e28dc11099371661f8c3d1071370e6da8dbf111136d66dc8db510ed36e66de8db910bd36f66e08dbd1095370661e8c3b106d36fe6da8dbb10e936d66dc8db510b936e66de8db9109136f661d8c39106936ee6da8db710b536d66dc8db5108d36e661c8c37106536de6da8db3108936d661b8c35106136ce61a8c33105d36b66d68bf49b6336b45f94daf97e236b63d78bee9b47368c55e4dab9b462aea6d4cda31571369e6d18ab69b4b2ad46d1c7a51565368600488130015367e004881100153676004880f0015366e002880d000d3666002880b000d365e0028809000d365600487f90015364e00287e3000d364600087df0005363e00087dd0005363600087db0005362e00087d90005362600087d30005361e00087cd000536163d887a70f7d360e3d787a50f7936063d387b10f7535fe3d287af0f7135f6371800a9af71b840054d798dbe002a6bbc6dd001535d635f800a9ae71af40054d718d76002a6b7c6b9001535b635b800a9ad71ad40054d698d66002a6b3c6b100153596357800a9ac71ab40054d618d56002a6afc00b0d5200226aec00b0d4e00226adc00b0d4a00226acc00b0d4600226abc00b0d4200226aac669000d354e33380069aa319940034d4f8cc6001a6a6c645000d352e32180069a9319040034d478c7e001a6a2c63d000d350e31d80069a8318e40034d3f8c6e001a69ec633000d34ee31880069a7318bc0034d37800e18b40024d35800e18ac0024d33800e18a40024d31800e189c0024d2f800e18940024d2d8c1a000a695c60b000534a62b580029a4f15a40014d258ace000a691c56500053486280800a9a3f13fc0054d1d89fa002a68dc4fb0015346627c800a9a2f13dc0054d1589ea002a689c4f300153446278800a9a1f13740014d0d89b6000a685c4d90005342626b80029a0f13540014d0588f2001a681c477000d340623a800699ff11cc0034cfd88e2001a67dc46f000d33e6236800699ef11ac0034cf588ce000a679c465000533c6231800299df11140014ced8886000a675c441000533a6213800299cf10940014ce58846000a671c4210005338620f800299bf10740014cdd8666002266dc33100113366197800899af0cb40044cd586560022669c31b0011334618c8008999f0c5c0044ccd862a0022665c313001133261888008998f0c3c0044cc5861a0022661c30b001133061838008997f0c140044cbd8606002265dc301001132e600482ff001532de00482fd001532d615e800499670aec0024cb185720012657c2b7000932b615a800499570acc0024ca985620012653c2af00093296156800499470a340024ca18516001264fc28900093276143800499370a140024c998506001264bc27f0009325613e8004992709ec0024c9184f20012647c00504ee001a646c00504ea001a645c00504e6001a644c00504e2001a643c00504de001a642c00504da001a641c25d0001320612d800098ff09640004c7d84ae000263dc167000131e607d800898ef03e40044c7581ee0022639c0f5001131c6079800898df03c40044c6d81de0022635c0ed001131a606c800098cf035c0004c6580c60012631c0610009318602f800498bf01740024c5d80b6001262dc0590009316602b800498af01540024c5580a60012629c00100a2000a628c03d0001313e01d8000989b00e40004c4b806e0002624c01d0001311e00d8000988b00640004c43802e) (q (ReplayFast.packedGroup 6 0x1e740b78f549f171e740818f6c9f132afc2f78ac09f0f2b4c56a8215043e1ed27c2c7991e32033c03c8f669f0701dc78c4f818f261eca7bfc1fd05013df63d9878d10461e4a7bdc7b30e5e1e4a7aec78d0f653d867b08f5c9ef30d441a587789eef187434b4f758f5609443e482549ee716e42e087a102de1e7a7b8c2dd05c235fa7b7c54d0a861e6c0b581609edb064c3ce4f499e9202140534f6b8cf21a627b4c79d00ca39827b3c0b1016635fa7b2c11f0232360a7a4cf33014a1f847a44f638f3a05bc0c94f6183aa16ec3d04f5f83a2075c3d18f5d8b861e7a7adc04d01993d6605d8ebd1afd3d5e34c8d3f0d2d3d560818e0a9c1f1ea43cb85ed192e383c6fc820f06920d7a7a9c6e71b093d4630c86231e9f09343d54f4d8252360a7a5c4d10f313d260388d7e9e8f1d941cf87b29e8b1b5473b87589e87093c3d54f419cd606f279fc0d30f313cf63d58f3b0c3a1ea4100824d194e094a79dc61f04ce1ea279cc4e90f313cde3308f1c9e6b186c3d54f33814e1f0c0554f31834a1e7a797c1bb0f413cb637987ac9bbb1e6c0828ddc9e57042c08787971e5310bc29a4f2784020932792c7ab049e201c1294f238f6607341b38e5e9e43193c3238d809e3f1e64266881d09953c7636987529e37187434b4f19819a1e6278bcdd7092a3a3c0524f15839a070c0e787b30f421d8c3c84f138f661d8c2dc87909e231bd43d64f0f84ce1c82786c22d0f513c2e1f581f29e131c143808d849e0f068c3cf4ced8f421e6425584cb19da16a2782c4a109561eda781c1c903ed3a0e28c8e829e03343433887b69dff13b427481f49dfb07240fa4efb8e121c0c6c24ef98f3e075c7794ef78cc23bd615487a89de706843cf4ee59dca2d82778cee516bd3b8e7718bba9ddf3b8c5de4eed9dca2d8a775cee516c93ba67718bbe9dcf1e6425884ca9dcb2d6c6cc8b5c9dc72edc6cf8bb89dc31e7c0e681a09d2715147494ed98f3e073476c4ea99d522de276fcea916ed3b767548b7a9db73aa45be4ed986ce068276bc7531dab1c9c769c18d0f393b463cc84c7099634f467c8d809d9f36646bf4ecd9b3a0c22765c5ad0f413b260d4879e9d8f1e6c2b18d7b1d253b163ce834b03193b0e311861d1d8308cc3d44ebf86f6060275ec4b3017a1e8275dc7a309c6176a75cc7a309d2176a75bc2310f513ad614d82951afd3ace14c82911afd38363d0879f0ae63832758c527024a1e7a757c141066e0572756cd9d06760c22755c79d02de382a754cb731b362dd2753c42f1d4b141c29f4ea389de176a750c3510f39398e2a68e629d3f1e8c07481f299af0f5c66b83da9d3b05bc3d04e9b8e4235b46bb8d849d331e5c037810b001d3a5e33b8d809d2b1e3c3d94e938a863612748cccd1b053a3e01284330f2d39fe32487b30ca239fa746c7210f593a2e67b8d809d1335246c04e878cda3602742c1030f353a0e2928d849d03122c2c74e7f9b0219b43b0878e9cfb1b243678d849cf7070c0ea8e089cf319b434d4e778e721cc43cf83730f6539d6035818c9ce701bc0524e718f3604440ad4e6f8f360584736c13b1cd705046c14e698cba196c32a80a500561ea2733c04d0f5539961ee87b29cc7153c09e8d851b3e360a730c1910f39397e1ed87b29cbb0cfc37d879a9cb71e8c07185da9cb3176c3d14e57846a1ea272ac3570f39394e6188c409b23364459a4e519b222cca727cd91166139366c88b2e9c9736445964c47988e2812724cc471405391e6238a009c8b311c4ff4e43988e27f2720cc4713f537166e289909b97372c4be4e3f9b9625ea71ecdcb12f138ee6e589769c73372c4ba4dc79b8e255a71bcdc712a938d66e389529c67371c4a84e319b8e253a6e1cdc3128938be6e189429b7f36fc4934e2d9b7e24926ddcdbb11e138ae6dd88ee9bb3376446a4e299bb2234a6dacdb51189389e6da88c29897312c45a4e25989622ca6dbcdb71149374e6e988929c47374c4484db99b722202710cdb910fd37066e088549c3f37044294db39b66210a70ecdb31081386e619882c9c331ec439e4e178f6215ea70ac7af0745384e3d783a09c231ebc1bb4e0f8f4a0832706c7af02fd382e0ca879c9c1317843d14e07802a1e5a702c1a70f3d380e3d686ed0dca37ea700c1c3034d37fe3d6861d0e4137f636787589bf7145c2908d849bf31ebc393835a9bef1cbc3aa4df583ea1e8a6f9c08500d60a5c0554df18f4212c43b485a89bdf1e9c3cb87ab041617d26f6c53b1bd714742968d849bd31ea410082650459379e3d486190c461eac100822c9bcb1be43d64de38e4e06426f0c6f50dee1e6c6efc1031bbb05ac0ad4ddb8106007c0574dd58f3a01ac0c84d91965236445954c4793ee363c4fc4dc39b7e24ac6e18c469b7f36ec6df8dd49b8736fc6e188f89b7737646dd88d69b7f36ec6df88da9bb3233c4688dd780da1e6424380730f2d375647a890b121a33844774dbb9b7636d44634dbb9b76312c45b4dbb9b6e36ec4534db79ba636dc44a4dd3911a223c6e6cdcd0f32115c22e879700961e6a6e6c047009e1e5c22c879a9b8b372c6e2897e9b9725c46ca89729b8b37146e18dbf12da256c6e88dcb121e23dc47c88e511b2023c4674dcb9b8e37146db8dbb189636fc6da896d1ba225bc4ab8dcf128624a46e58895114e373445b88c711b537464ae895b0fde) (ReplayFast.packedGroup 6 0x42065308a62a0ff2a1c544507d950e2a2a7eecfdd152d41ee7ee8a989fb73f6c5aa50799fb62d4a83bcb7f170541d65bf8b809fb33f645d850739fb22eca7ebcfd7178941c67eb8bc69fab3f545e7506f9faa2f427e7cfcf17f541b67e78bfc9f9b3f34602506b9f9a301a7e8cfd1183141a67e88c1aa0cf281c5075065940e2842831ca6114d141865308a6aa0bf2984536505d950e2a3282dca87151d41665438a90a0af3f7454d50559fba2a72829cfdb16ad41467ed8b58a09f2dfc5c2504d96fe2e1a825cfd9176941267eb8bc8a08f3f545e95045940e284a821cfdd153d41067e88c1c9b97372c4c7503f9f9e2ffa81ecfcd181137166e289a8a077328c64c80aaa073008c0178ea50f2d40de1a183471b0540d665282eb1afd399e3cd86f70de6399c0ae50338f361bdc3798e6702b540c61fe83f90f6d40be015802d0bfd40b63d08085033e3d9c0dd4e559caa0d2c3a9502b8f6634fc6a0878ea02f1e746ea806b033202aa7cfc6d70f59409e29b8d110a6940463d6879d2022409c3cc83b10cb6197406f806b1f3e02940c6802f021e3dfe36a8534a02b1eb436a8534a023409c32d82a90f3a1e6406f879b07620ed47cf806b014a3c6437f86eb005e3f946e69010a00735d43ac4f7b8f3a375c2408ff1031940a621787969ffb10d421587b6a0171cbc3d94fdf8a0e14e2813d0270f393fe66e6804d098d409e32d865d0c9219443d690270f423fcc7fc8797004601bc0528fdf01be132c6e6900b02161bd43cd500b8f2e003c100900a9ff33fe43248651204e1e847f9865d0cb61eb41d783b1102e3ff47ef8db31dfe138427390290f3605ac36a87210dda1b947bd90031bae40542248f7f081e141c29b90219ae236127bfc5350a7a10a46fd8e830f6e1e7c38581cd0f65400e052818d0866144c29a4f7b898a01ac26180a5031a008c21985130a76106c6b88d1b1b093ff678f80df00d63e7c05284330daa063428985349ff3192432890270f423fcc32d865d0f5a0ecc1d883b50d1e3fd406f806b1f3e02ac0c683b507663fe43cb806b01be18643d586ed0dca1c7c37a879b009a03547a88cb518b607f40878d7f1ffa02143cf4ff59e3e132c3cb8dcd1fe9409e32e86510f5a0ec440b83b507320e543d990270d0a186480987ab0e3a3dec801879f02de069403e80851afe01d47bf501d80ea35fa813c3950f660e5c1cc865d0f5a0ebc1d8902720521e6c0b586d50e421ddc37686e51e12365480e9021035e3bfc80b50219b2a3db4730810f021a40846c15017835e374c0fa878901d21a62810c6d500ca01d40c28d7f204214f47a28e830a3a3806700879ea03b13a42f287851ee61d647b68e611ed2043403a8d7f2042360a814c6f50f59409e1ca87b30c9219443d683af07660ec437a8db3204e40a46e6901d1bae405c73050298f5a408c0d881fb0daa03a439085e50f121a62813c1f703e606bc0d880df1cc2375c03784c70f2e3734812c4532047057c3cd5021863a407e1b4838ea03b134c2638ff301be01ac3d081fb035e398280dcd051b0140660e181f6a02f06bc0fb8f730bc940563248651098e13243438eff1fe61e841ca90138386072c3d9879f0e5e1e3a808c5630a6a14fc364900f9a2e3612806c74b0a69402e37987aaa01312c476550078cda1a62802c7b3072a1e82801ce77079e1e4a800ccfb1d953ffe67e8d011d953fde7fb87aa9ffb1e747418f290a7610cc7fdc0df00d602927fcc6190f5601147fa4ff784a208941274ff58c323d4410087aa9fe7129c2588d8098ef03fc0ae8c7700253fb60bb8fec9fe3042c3cb4fef82161e727f6c0fd1ed93fae20c87969fd3073c2e7879e9fcf1e7c6c28e830aea16427f2c50f1da53f8e11b8fe1847a1ed27efc0e509da1e62717c39307b5370e3cc84cd1e3e375c3cb8e1d8216065a6d9c4e909da07ca6e8c6190f59371e05b8d7e9b7310bc21984310f5201ac07082a10149374e0b7817b0f3e1cbc6e7ce830b2136f66de89069b8b37146e5cdcb1b9e36ec6ec8db5189636dc6e98db91b8221a44318dc712d2256c715809711c9373e6e78dbf1b8e25a46e889069b9f371c4b58e3712d2373c49f4dbd9b7a338471589089b7b36f46e088691b72374c6db8c4b1b6a376467088ea9b8337046d98e1b105620a470e883b0f8220f26e3cdc71b8638b448c89171c5e24c43f889329fbb3f743d08fdf0f462a540e58a929fbb3f743d98a950b962a4a7efca951ec22a4a7eeca951ebe2a4a7edcb4f1b2e2d427eccbad1b3a2eba7ebcbc30f5a1b5c5e04fd5979636845e64fd1982a305c7e88fd38ed61e827e8cc171e8e30527e7cbf70e4e2fe27e6cc011cee300a7e5c16f03213f2673b872f1cbd3f1e091811d0f693f1655f85e915813f0e04080830f693f067b98f309f7f042c0ae4fbd8b1e1e7a7ddcd9b1b013ee66148c2a9f6f040c3ce4fb5837a1e827cfc06b1f3d3ece3d183ef03e53ec608d81170f693ebe10d87b49e6b09ac79a4fad8f3a0634705835502e635fa7d5cd870f6d3ea61f38f999f321eca7d3c981021e260a7d2c1630fae05827d1c9930a4e26527d0c5230f6d3e7e01580a49f3b10543cb4f9b8392070c0e587b30f3e3e663978f8e9f2f39dc7c74f95842e1ed27c9cdb91ba53e4659f8ac71c9e2b7458e8af316113e0e3cc80431f053e3e3c887b29f1b))) (q (ReplayFast.packedGroup 6 0x154a898c76f08c144be0ee82daa25b07741b1512b85da0b62894c2ed0119449e1768034a24b0d240965123869200ca7e9c37b06f1386e1bd835c9c430e9c1d24dbf874e03026ddcdbb1b7d388e6dd89209c5738ac4904c4b9c56312a7c9cf93123941ae835891c9b6f36dc48e4c4b9b6e248a6decdb71b79415e82b8c24a08341046115053a0ae308a6d6cbe51b59412e8258bdaa0ab41545ed5051a0a2414a713d0511729410e8218b949b232c4c6c84ef196263bc26dacb111de138a65738afa9bb32b9457d4e4195ce2bf26d1cda315a141666d18ace9dd73bac567505fa0be4162754d05f1d5141de83b8ea8a11328b452150879456290a833ca2b1489311e4ec8c46a07f276c6234fd793b63f5a6e2cdc5138138de6e289be9c5b38b471b4dbf9b7e40fa832ce2d207d3e4e7c989029b6f36dc481506b9b6e41aa822cc271855387e41d8e1ea07b20ec81e5073a0e62f627eccfd917ad414e8298b96a0f3414c5c94fdb9fb641e27eecfdb171d41e683c8b90a0f741e45c64db79b6e23aa6ddcdb71b753e4e6db8f92a083304c820505798224102834cc0f20d13f466068fd09b5b2fb46d64db197d636c26d7cbe91b5d412e5d2904aa0ab2e8c8255051968a4142821cb4320a136465938d909de32c946c84e5196463942772cb211ca1393e58f8e4e9ddb2c747274e4d96363932725cb191c95368e5588da29dd72abc6d14dab955a36aa76fcaab1b5536a65548da89b4f2a9c6d34da5954a369282cca8520b13aa65419058a0b72a0482d4edd94fe416a82eca7d20b93b6e53d905ca0fb29e483e507f94ee41f2712ce2520fd41d6539907e9c4b389453a505f94be417a83bca5d20bd418652d9060a09f2964830506394ae418a826ca5520c5420e5299082a10b29448414ee39dc64212840ca4d2109389671290809dc7293c712ce2514613bbe51a8e259c4a2862774ce251439311e4f98c469faf27d46234e4993e23922838c9ef1c91391e4f68e46a09327ac7234e4593d23912721c9e71c893f567ea8e42a117278c7214e259c4a422a7eac9e51c4b38944e3506f9396389671289aca08f26c4712ce25132d3f3e4cd8e259c4a261271dce25131138fe4b38e3e9c7b259471e506da0da38ea71cc9611c7538967128e38a0db38944b14e37928238da81fc93f1c6d38d649e8e349c6724ec71a4fcd9f9a38ca718c9371c6538967128e309f9b24e4712ce25123536f6712891e9b7736ec6de4e2b9c5636f2712ce25120141ae4828e259c4a23a27c9ce2511d937066e08f92a11b42347c94e53985e394a70fc8291c3d40f64158e1e9b5b36b481e4db19b6241aa6d7cdaf1f9936b66d6903e9b6336c48364daf9b5e3f3a825d04b208d41ce839906e9fb33f647ea504ba0964122839d07320e13f667ec8fd6a097412c7745073a0e63bba7eccfd91dc5412e5d5904aa0e72ea48394fd9974e3f62828d0512099414e829904e9fb73f6c83b5079a0f241d2828d0511db5414e8298edc9fb73f6c7545079a0f23b7a828d05116e1414e8298b6e9fb73f6c5b65079a0f22daa828d0511dd5414e8298eec9fb73f6c7725079a0f23bc2828cb4d20a1414e5a590529fb72d247ed5079968e41e282cd0592085416e82d9054a0bb417482b507da0fa41ea83fd07f1fb942065259080988f311c8224e499c924192723ce4720cd391672290869c87390c844508ba11627847204e3992be38e2718c9351c6136de6db8dd89c4b38947144db79b6e36d2712ce251c4d36de6db8c4a9c4b38944518e2310ce388270fce1f1c3620fa7a3cf471fa5448615186590f51447e6168c2f1ca540b60cd902ca07300ac81c511d8dea1eb274dce9b0f59427e84f879aa027072480950338dea40ca795c1031e553d567aa879c9e173c2c3d1511b9e061e8a751cea30f453abe757879aa233373422f4de78c3a379a707ccbf1c1d335e66b87b2a22f366c15f5115837e1e82889c1b90f4144461eb87b2a21f16c43d04d8f9b1e15b2886c5e30f45442e2ef87a2a21317743d14d8d9b1a137a883c5a70f4144162d487a0a20716ac3d0510184a61eaa87fc15d0f3543f611787a8a1f713343cc50f980221e5a87bc58b0f3d43d62d787a0a1e716243cf50f18b261e7a877c5910f3d43b62c6879ea1d713243cc50e99b12111a873cd9b0cd543966ca8502a1c7364c23d50e19b3e1b0286fcd8d01b543766cc828ea1b70f643d950d9836e1e8286bc3d50f6543561ef87b29c2339dc70850d38c061ea2868c4170f2d433e0c7879c9c3339dc70c50cd82c21e6a865c1630f3543260ad879aa18f07e43d150c583ee1e8a861c1f30f4543060fa87a2a17f132c3cc50bd898e1e6285dc4cf0f3142e620d8796a16f03443cc50b584a21eaa859cd97050142c612a87aaa15f003c3cb4d8b9b1611a2856c6010f5142ae2ff87a8a01f35f480750a98f32429e27484cc9cc7051c73150a582ea15cc3cf50a38f42345c68c85aea14336cc34b509f8216056a80ac16b202942763ce8f691eda35fc07e814b1b0608ec19a509b9a4a426638387b699cb01bc01180a499bf337c672853aa12f1b443658d84a12b01f40428d7ea127365c31a5091838607343d087630f65423e385870d0f6d403e6b8900e9b833704435508d9b8221a2845ca07141142265038a0aa10f281c506508594c22992841ca6114cd) (q (ReplayFast.packedGroup 6 0x46d68d1879b23be46d43ce879b192e1b543d651e58efa1a6a64bc7b30f461de43b190910f4205bc7da91d5192d47363cc8d8123c247328eec06f0216382a70dd18b0a0e467c7054c97827204fc0a087b30f4603a407380dd0ea61d6477b86551cee1cbc3d48e051e62023c04b8e611c1604340a58d83218a3ebc6638eb7192e0fc46fc8e1b07e946d63ce87a301d21e6c8d191df039a1eb436a87530caa1ea4324865101be1e643bc86f30dee1eac8da8e9923c23c7a8efc7a323be477436a87aca3bb1ecc3ce872501d2037c3cc91dd0eaa39e434d8d47234e3fcc8f081c30f4147763ce872501be1e6432491a71fe61e840e191dca3c70ffc87151df8f3a1c943d180e901be1e640e687ad0daa477c3aa869b234e354c6a391e19fe61e846c0816f09523cba8efc79d0e4a1e6432491a71fe61e848eec16f1e5e476e25a84a91b0147666bb8f98a3af14f440c85369d331e5c011820100923a628eac7a102ee474e09d8fb4a3a31b943768e82a367127c8d951cfa1ee340487751ab8f3246ac8e6c47f2175472e7d790fca34b1e7403791a4a3931e6423f84492175471e86387ff218547166d69052a387052c7da51c1a2f636b28dfcb0d232d39ae3d0879d1eda3ed407e810d1cd5465e3d58b172376465a8dec4a3095a1eda8d4c4290f6d46ae8d591a8a3772afc1018ac0a35f27140a189c2a36712943db51a38f36468c8d991af0ea61b543d651af8f3e1eb436a87550b0246828d9c79b234646cc8d7879e99ef1e7c3bc8d790ec23a0c6c28cf71b0146be32a87a90f5a1b543ac91b10e6a16043cd86ed0de636143d5879d207214f48c585070f2e01bc8dcc201009242ba67dc7971b9a427a8d4ccfd21d946ce391874b0f3e1eb43728e832341469e8d3879c99ef1e7c2ba90ed19ee33f487d51a38f36468c8d991a90f3e1de46bc8cfb0f661cbc3ac8e7f0d9e1b247f34cfb8c9219443d180e91dee1e7c1f38cfb0e6a46e437687aca3731e8c86081c923713ea63d683e70f661d7c3808fa8a35346a43cf51b38f36468c3cf91ad23661ecc39787591cfe1b3c36491aea3671e6c8d191ad0caa1ea432486511dee1e7c67d87490e6a1eb43d191b303921bb48dcc7a123621e7c3d18e831b0a1e742b790f1236f1de43b48d8119ee122c67e90fb01be01ac0554cfb8eb21b543d651b38f5a1bb48d9879ca3631b943d651b38f5a1e7c8d991b10ef21b9437b8e83236a360467b8cfb21e146d63cc8d511aaa3fd434c51b38f5a1e8c03580df014a00bc29b86e51d0546c63cf87990ef243ec37291ab1aaa3a0c6c08cfd21e146be7f3875f0ef146b68d4879ea3573fcc3d0817b1a0a3cbc25a8d80a3531eb4391874b23421b9474151a7a1f63c7c6eb8797234b042c76a51a38f3e1eb436a87530e4646843728e82a3431e7429e85372316206476a919f80de1e5a8cecd531b013e8628f8fa0a33718643118cb32169466628f85231e093ffe3d9879f0f421d8c74a8e870ae23ffc7de5197958a3b9456f8b4115e6389c5849055232b3bb45cf8b3f20f1464e6c0857121e146462dc8f730f4207547024ecd83fe3b328c7ce011e62311463387b4a31b153c2a68d84a317043c3ce51899ac61d4a8c3c1fd216545b629a902722d946163098696a3073a1c34d51818f663d7c888517f83da39628becd53217545ee5ef8efb17b940162db85c520093d364ca812113253ebe1098fae9d0f19cc7434eb19d623d328bcc5070a223c228bbc0fd22ee33246c1517781fa3a4470251758f56012479351738d921d546ba853ca2e3246405a8916a2df2b5410e8ad29a273cc46688ec89e4f3c9c3d54d159a2a344c87a516d9ad63c228b5cd151a2243ba744ccfd1d1145a63cb8feb103e42e28b3c72f1f7945967418536a2c731cc74851459b9a45128b0c1711ed9453e6c28f090e563e3a7e6cca31d913ba62178f7ea1130c9c1908d82a0db2f7c3878bdc9b833f3c6e08e331c7a262c8368e391366411c72190651c7e26344d089b91b9638dc4d389bb207e275483890891dd227448248a29144a3f3451f8a3b146e3aa4830906321063bac76e8edb20fe376476f8da91b4e2b2c5638ac515c22b7456c8af715e62bbc7788b0f1616453a7e3c8271d193ec67d88fc71b05457e74d8758a2bb361c3da515b8bf617e43db515982d607ea8a8cae315be36d48a851578d8645563958758a2a73d9c88a515195ee2bcc5868b09229f3b947768b41167e389c83c8b9f20a945362da85c12009452e6e6855d21fd45261c88397228f1ecc2dc87a0a28b1574864514388a21eda725ce4b167545065768b069b6f2bb45814e2395862b5a6d2cac315b538967128da4a0eb41d46d250839466420a840ca3321013f567ea8a1aa117422c50d4fcd9faa288271dc9af1391411e4d789ce9ddf261c4cc4e39930e267a718ce311c7138967128ee39dc63bbc774cee91fab3f54837d06f208e3f3e7e78e3b20db41b46de8fcca03340643d14dc19b82388a846d08d1b6d312e8468c4a9b7742346dd513fa11a388a712d08d1c493b8e8468ee29ddf42347774ee9a11a3ba27ead08d1fa941be846906ea08f42348234fcfa11a3f3a71dd08d1c7541b6846906c9f9b42347e64f93a11a3e4a835d08d20d536f68468dbca27b175c3a1513b8d061a0289cc683092144de38c8716a26b1c642fb51338e32) (ReplayFast.packedGroup 6 0x3ac3ce879b0f5a484490b90c70f663f9c0b787790ec63ed4797814b029e05346278e0b00ea1bb43d9875f0f3a05bc8ee879702d205b436a916b1cee1cbc395877b1e6238046c28fc7189237ac70d91fba3f61ea28b5c6d50eb1478e6c2808723c5383e7078f429fcf1ecc3d087630ef13e6e3d98ecb220634748a752178f461e7436a9217039a1e7c90c91d1234148663d186d501d61d4c77b91d11ce7475c29b87971d1e39ca90bc7a30daa1ecc7f492170f3e1cbc3ac87550e461c948d2879724323e6c3b0875f1d0643bc87b8d011a8636027cdc7b30f3e1cbc7f486d520263e6c8158d090e021c147848e831fce45ac87790f70a7236046908d1d1d1247a46a7844921d148663d987a10ec63e648158f091fe615bc76552178f46466c3918725234a1e5c90ac1c30f4242443d98fe90daa1b9490a872d0e563fcc8f7d1ef1b0948560e190910f663fa478a8e951a12484e78490a31a2a1e848f6853b220612ac8f452118f361e743cc806b1e32013437987aaa41f42448cd91f91bc5481e3d984a7240e3fca906d2071b01482e56f8af3161e3b945a08e2720aa2e7c83c8b3f1dda2c245858b0115fe2bbc11f8ad91afe2b541108ad29d13354c7444ebf97122e2c16f82e31afd31ee63d8c7503b2383475f81daa05f1e6406f87990f3a040c0358f831e32382c3cb804d03321eac8f380ab015a1ea477b86d30c2e179c81752099e3e42fc3cb8dcd1bb9481e743872d1d29481647f8b67014a3704901ce8f10c9480668c9104a3ff1eac85a8f4f03fa47c28e6cd97198b35fc84a81731e6131263d58083010247c43da825f216931f607480dd013a026c04791a31d92344c6c18cbf19763adc7868c7d18921ed265ec7630ef1401e32486511fe5463e07380dd01d2037c3cf879d0f361e848ea816f1e5e3ed48ee813f027205043cb917d231e401c6c1810d06b232fc65d8cbd1c1643246eb809d0136023c6e68eb71e6242ec64f8f58a00f1ea43cf8d131f5e020c04b80990f6a401c87e8cc7198a3812803c26304be1a5c7ab90070f56194422a91cc98ff12a425a8f591b2e36048bbc6492305463e3cd879d0f3e1e840b791dd0f2e3ed40a08139027e3cbc8ea80df231e45dc7058dd7011e42ec6898dcd08aa360c864833b0f5545de3cf816f021a45dc6c180991a25463e3d987a10f3a1e7c0b78fb5028204e409f8f2f23aa1ea405e80bb1d6a45dc7058075011e3d641b88f30a2ef1ecc3cf816f0f52039c06e810d22ee360c1b78d131f5e380486b918f012e331c63f90fca2fb1e743cf87a102de39ac8be8e60a3fb05d40b79104a3db3c2428391eca3f710c429d51f982ea05bc76551eda01e152c8f651f7a01e14ea8fac44f1b1547ce28d853aa3e3020c0408fe3212947be8818d1d1d9547b629d91e9885a10a48474d0397be40dc5ee517d811e344a8dac79d0f361e8c8da816b22fa431c68191e921221de28f5c0ab23ce3cdc3d451e9a36a45f468187a30f3605ac86390c30ffe1ecc3cf872f0eb21b543d64fb18daa1eb2681c7a30f5a1e6c0818ed500d6375c85e8dcd1bc13a062bb8e80a2fb46d43d1917d1a063ec48cdd0910ef13ec63d18d0301be03a407380dd0f5a1e6c0b591a30f5200ac36a8753192e3bdc3288fb11fc21bcc3d54d0381be1e64074879b02061c9c3928f630f42469c7f98c970daa1eb28bec7a3236a1e6c081816b0f3e45f468187ad2363037c07486d50ea61d6464b86510e5e3ec43d9916983921e82681c7a301be03a43d686d5192e3b546eb87271eda1c943cc879b234e42f47f98dcd0f4206b4865517da36a45f43d691cb8f46037c07480e701ba468c3d4802b0daa1d4c64b8ef70ca2472c7d8c7991fe642fc6e68de0a3971e6c3d191a302d63f8437987aa9fc31e6c8ea87a10f52040c7f091cb007e1f5c86681410272422409b91ab0f6a3ec46248cbf1d6d46ae3d4825f21fa3c341098cbf1cdd45f63cd81030f463b5404d809d234a05ac06f80e901ce03743d6879b02063b546eb87250e4e1e6436a8c97234645f43d591cb1fe6469a8e5c79b02061e848ea91caa2fb1e5c3cc84550c3242ec34c869722fa1d146c091ab1a0614cc2989168a3971ea43cd8fe1007e1f5c86681410272422409b8ecd1f6239bc12f91ca9fc31e6c86490cb1d5e0cec09f81391fc2360a8d1c6551eed3f863d490891f5e43f41238eb6a36b46d43ce4f499e66020404187ab009245d4011820104be3d247f08f42a36b46d48d1879b2362466c3cc806b1e32013479687aaa3cf02ac3e780aca3371ecc3d1919b2122070c7f487a10ef21c9c39291a50f2e479c7f9872d0ce63a528f3cf1f1d9605d46ea519b8f661e8c863919b0f5a1b548f387530eb21de43bd86911d19479e3d686d50f661c9c3918725234a46848e187970ec634fc78f8db900d640548c58ed49a7f1b543d98ff3094212ac39687551a7e3e04784916d0a3610b484751b1a36a1e8c8d1879b039a431c86087ad07ce466c3cc806b1e3205540a68e66a3371eb436a8c9723363d143a987591dee195432887a919ca1e5c8eb8d750b0e46c43768d85204e14747478e05014a05bc03587a11fe63c7a8cdc7270e4a46948e187971fe63c7c6ea806b02e63b54087815502ae405406a8e8f086202943d4865d1d6a466c34b4c978c921d546a3869aa3871e840b791c31ec5)))) (q (q (ReplayFast.packedGroup 6 0x38a46ec8db521be3f8c7c88dad20a63ee48e6915c9fc7188c3d5879b21fe3d4485a8cdd03fe3f8c7318d8321ea0dbc0938ef89f2346ec4ef879b007e05347c389c315c2274457b9049161a288c7728a3b1682389c82690551db62e7c6d48f9120f1437e17390de9bb32c0411f8afea22f1eac041808123fe47c401f911705ca1ed28aec4b3079a1e5488b85c923e208f411b8f0521be45726c3c4b30e3a1a746968677222e08f411b91f121be1ed46c38f051a52349487a4c478f561e6c8fe913921fe353c73181ff1d9a3d3c1148227014d352e3d587271daa479c0aa8d4f0536461a674c7ab0e4e1e746f18f6d00ea04340aa8d4f1e62344c707c371078e42728fdc79d0e4e47ec8e151cd8e5a1cac8e6514b8bda42aa8fdc7b3234a1e5c6ed86e50dee1dc439287230f3a1b5427384e123f63a3430e8f490f521cb43958e11239b475c7f991e39b0a312668b91fca3f71ecc8d287970e461e7436a870b0e1a3c248f690310a0e48640ba8d191c2247ea90cd10521ca146c7824f498e3a1a247c04fd38d1e401c8eb8e8d201e47f2708c7230e4e1e746f18f6d00ea043c0aa8d4f1e623b246898deb0a763a3c0538295054238441f88fd307e93f9e3cd87a30f3a46d407587ad2422485c863816902da3f9c7a4816f23ba48648ea91c31f6a3cbc0a5814f029a050409f8e0b00ca01d43cb86d51e5a376c62487aaa4331e8c3cd91b50f5a03ac90892170f3a431c7f390c107ce3d243bc816f23ba1e5c0b4816d0daa16943b487670b42486479686f70dda478c3ad8e771c0a37ac8e687a90862187429d85071d35473673b8e051bd63cc4040808300fa1eac3ce91dd0f2e1b548e6862304be1a743da8d47007e426c6a7829b2295478e3ce91dd0f2e3bdc34786550c92194474687a92136478c6c04c4998921d6c73b8f311a9e47c47074c499dee19543d48c49014e007c6744ddb8daa47448eb4ce98f563cc468983711b0635fc65f80b91fc63d0a7a4d1b50f4603ac3d692110f3a1e6c90b90c11fce0f9c2708b99218e2f9c0b4816d1f4e28bc36a89ab12b6277c6058e531546307c3d08a6f24321de452487630ed21d9c79686f70dda3ee43d590531e922da43ad8e7719d2166c2cb85991232285c4e2913d17be37fc7468dad0f522bac34486231d322e2c8e68ddb0e6635346a58d8511ce2b542838e2b1c5a38fc4c68c471de6479c6f58dd700d614ec872840521d5311e58b8dcb1c6e311c84390770f5646ec7758dd9134e26ec4ea9071144e28fc8278edd1dbe2b2c5708af71de22cdc5ea80830102066c8ff8993009a00fc4d089310f6a26dc71989d11c7a41244c58a23133a28ec4d9904d139a3b6c7218da9143e2b1c51b8add210a2bcc83f8b0f1b4e465c580823915fd376e0b8879b0f563a64311909b227247fc7a890b51de6479c0ff82031bd6061484990ff1b0233746c18d9f1b0a141c858c3ff21c944f638e8d6d1a521a742e88d470baa44f470c4ce98f5a1b548da8fe70f361e743d180eb2422485c86387a1243243041f387791e5a1bdc3768f490eb639dc5b48c0b183e394c3b18fb920a62f5458b87ab0ece1da45248a6f09c2139c5cc8be702d205b44d58fa71b9638dc517895b13be2a8c89b8bdf1bfe3a346d687a915d61a2431186131d3246ec8ba8b8b166e47340b98175142e33a425d84b3095612fc2d18917126227148328c471c7e421c4c69077134e3bac4dd89d520e2289c51f904f1dba3b7c5658e2921623fcc6cc8d4d1a96239c56a8e2b15c238cc57b8e3d1de2262c4d189b713a241245118a3b209a3b6c6d48ac715ba2bcc5878ee51682389c82a8b9f20f22cfc7768b0916022bfc11f8239048a3ad46bf80750156376c04087b4a163271459b8e7716d22f5458b87ab135623fc6cb90930be642c48f888e51de637ac4ca8d8f0f6e10a4432853b0a0e102c6c2903d1ae62b546e04ce982ea1e6c3d58e990c26188c3d086d5221e45ac6c28733213644e48ff8f5123ce07fc0c28e6321fd44e66e6804d21d5426e23f84851b0145ae2838d170a9615248d4853aa39b1eac3ce8f311c0a01f4041808123fe37ac01f81550f6a382c6eb80750126452c84a91f109660b9488b51379cee1c746b6869d1d36351c6968e190e7e1d0489b913b0cfe0f2c17482eb0e2a34948e687a11fe645ac6c04f499816307c72987a10ec63ee48298bd5162e1eac3b387690f4603ac9088a6f0f3a1e6c90b90c107ce13842738b99218e2f9c0b4816d1f4e28bc36a89ab12b6277c55188ff1dee1a3c32a86490d0e401c3288b6716723a343d48aeb1b022e2c48c8e9923763d2423f909b0b2e166469489c50ba2174c89c9099207a438c043848f11ca479c2148ce719d201ac43289950a762b5449885071b82470284cc3ff07f60fdc84c8d84a3c7364c3d5879d1d32452c6f58d7123c63b2284dcd930f361eac3ce8e990f421b5470d914b02ea443c84d806b00ea06140c490eb1b9a353c87f80a71cc607fc76682291e9d426e05280ab1d1e021c29d90e30a0e0fec1fb909b1b09452e3d5879d1a4201ac03a90eb1b9a353c7988ec91a26029c1b883c918863a3c6bf853b2316452c7b68c71025604c48968df9197e3d0c65990df1fc5353e3d591f123fe20047a14d218f3a02947058e8f021e14ea70dc7a11ae2403c6c2916b8af2443a7f3c7a3236a) (q (ReplayFast.packedGroup 6 0x3a3c3ab8dff1e36187473b8d6d1d361a748558f311dc234246a38d2d02e637ac70c90350a761cfc3a08507226a44ec6f78d310cfd463e8c786f50f5934067058e611982324c680518f8f663e648da87a30f3646dc65e8c9901d603a48c78f2d0f561eb48d187a91d32376c3d0879f02de3cbc6558fb5028204fc3d6816901ce03a407591d5238631f4893518f8f461ecc3cd8c9901d646d47cc91b7231e1e7c67b872f1bf9463e3d987a301d2037465e87a10f3605bc8c7872f0eae19446df518f8f661e648c787a2a3b31ecc8ec8dd29b7f1e843cc8fb51e5e04fc6559127192a019416982d51b7e02fc77cc4b51df1449e7308e0b19260434680c2d31a0237e28c7c0e901d632f48c791a30f5932668da8f99236e1e8c863816902da38443d686e50dda3262897d1fb1bd6381264cccbd0f421e7c0b78f2f19563ed40a0814b0f5a1b548ea91c31c16477464980650f2e42546bf8f311a263b2473b8c99193e360c6f58757014e32ec65f8e8f188614ec0958507026204bc6c28f09225e449c74690e105a600c479a85fd1cad46de3d180df00d61eb47968e110daa1eac3cf82cb058a0b3c84a80ab23ce3bdc3d487570c3a1a743c18e8c9f331e743d18f990ffe46dc8d687a32442430c07580df188e1bd43d64c478f36040c76a8dd7217a37346f087aca35b1e8c7cc81cd236e07247af91ad188e1e6a8d6cf99236e1e8c0e6879f0e4a07243d087ff234a38443cb80eb01be03a40ef8f1f235a1e647f990a10f5a1c7c64b51b7a36e1e8c3ff9221218603ac0e6879f23621eb2910c16b0f361bd43d651b78f4607243d081cd1ebe46dc37a87aca36f1e7c3d1879b1c2203ac07487ad0daa47448db4e118f5a1b548e891fa9f331e748da8f991c22488439287270f461ecc7f487711b8648546eb806f0f2e3a1491186f50f59488e3cd816b02063db40d690cd0dee1eb2742c7a1240e3b2c87590a508a63a147b652158e4e3b4c081879b0dea1eb26e1c7a3019637843d64d01a2560d82708cf990f3201ac7088ed502061e6c37a87ac9c231e643d18f9900d6037c73487b30eae1cbc3cf90910ef13e668da8f990f461ecc7f492210e4e1c8c39287711c221e7c39791d91d063a5487b90ef1a023a1a708ce110f45483e0b98f689c23070c3d087b31fd2481c708920f23f21e6c064806f1b861e5c90a87aca4431e8c3d9919b0f3e1cbc3ac86d50f5947663d9875f23b145763b1875f1ba61e82740ce810f3d3e663cc806b0f46037c3d98fe90f5a1bcc37286ed0f560b143ea82cf1e7e3e6439287711bc6374c6318f9b0f4235fc25b84b922b93e663d686d50f663fa47cc87a103861e7c90fc72f0eb13e663d6806b01be1ecc3b18f99212a479c05587a91dee3c726a1cf2d0f553e663d9879f0e5e3e6474a87570eb235dc33686510d9e350a90ec79b0086427a6d0cdeb1b423ac290dd08520fe369a901d20310c5470677b8651015636046cd90949ae71bd43d65177a13612148bb4ef99eb212a48aecd991b0145a63928fe923061d1480391691cfd3f8e39a87589c5700ac75a80a4a22f00fc02087b49b0f2e2433e8b8aa16315d485851b5a36a1bd43d64fe58a16467c7f250659e3e1e5a749c0891afd3dbe3cc8dd700de42f422987969a871e7c74190ef21ee15c42b78d811b0a350c3648754988f1e843cf87230e4e1bac3b88e83188e1cd47b78e930ade43d2623c7a10f3e43bc2b785731ede3db4364850f0a79352e3968ff29c23073c0e19091241e440c6eb806b0aae43aa879c79f0f421ecc3b1872f1f3243d480790eea3273a1c74a4cf78f3e1cbc67b51b78ef21da43cf8753192e3bdc32891b723253dbe37586ff1b0940be36d87a899ef1d643ab86c90c92194467b4fe79fd21eca8dac7a3236a03ac3cd8fe702d6430c86387ff0f661eb47f4879d020640bc7b787270e461c947b690f3035a1bdc8664fbb891a3eec6bf50f38f661e7c39787a10ec615cc7cc8e951d9643d4744900f21e53dbe3d1879b1fce46d43d686d501d605ac86190c70ffe1ecc817879f0e5e1d62817c79d02061ecc7f49091038640bc3d087790e4e1c8c3928f8b02ea47e487a8ff30e5a1bdc78a8f6f1e1133a66c280a51d1e409a7f3c7ad0daa1e8c8da80eb0f361e747f3879f23a247ee8d08e731dee1d4a90bc36f21ad484674191d69fcf1e6c3d1879d1fce46943cb87230e4e46d407587ad2422485c863816902da430436a8f2d0dee1b946ed87ab23f605bc7b18de3021e055403a8ce90f5210c4806853b1bd63b248f890b51e863cec8a54ce999d238428fdc7ad0dca1e8c3ce91b501d61e6c9089217218e3cb47f387710e4e470c8d287970e4a1c8c0b4816d21821b548fd83e709ce13846a587a90862195430e8dff0d3a42b46968d451ade3fcc6c2850722d6480429d4d4b8f4646d407587ad24221e743cd92172182431c0b681691fce3cb48fd83e709ce2e6453791a50f2e376c52486f717aa2c5c3d586e50ee21c9c8e187250e462f9c4d58fa71b9638dc51786d512b6277c6058e531546307c8dd8ce902e605c40ba8fd3142e2da46a58dd700d601d40c28931188e12cc7f989171b3241946bf8e3f131a269c4dd903f210e41dc6c38eeb17be37fc7468aeb0d12188c3098b8b166e445c4728e2b1c6638f44c589a3136e275c8388a27147e413c76e8edf1596) (ReplayFast.packedGroup 6 0x1e7c3d587ad0daa3bdc32486550ca21a3c3d48d811d1a426487180871a26437c0538d83003e07fc3da825f220142663d69099081210148e04d019a02382c655814b03813e9e537918f0f463e6486083e7236a1e6c8db87990f5a1bdc37986e50dda431c0b4816d1c221de43b48e9b09c2302c60f8e5319323ee4829879f12621eac36a8be71f4e28bc690817102e605d450b8da31bae3254037818503121e5c8cb8b690eae39dc89e8bdf1bfe3a346d687a904ce1a245c5920305a6425475a82d71dc2029c8928deb1d1e007c6845203954629244ef89ab1b9638dc9018dbb12b638fc4c689a7137640fc84390770f561ea48dd8eeb166e2bac3d190c107ce2e643cf879b218e05b40b48b1717aa32946558ca71bb2435c48b913f1c6638f44c589a3136e275c8388a27147e413c76e8edf159638a46da8ccb21be3b847c88ccd21fe440466c81ff1b05332e59b8aeb0f522c5c3d58bd50122024c0408f9121fe440466c81ff1b06330c66590fca32f1e6427384e1173229243cf89310f561eb436a8be713be1e6c55187a31dee192480386550ca21a3c3438d8122721ea45758b391d1a2e2c87f919705a642546bf82d7014e0dc48928e8f003e3b846f58d09825614ec6cf85071b09465e4d58dcb1c6e480c6dd895b1c7e26344d389bb207e421c83b87ab23763bac48c913f1c6638f44c589a3136e275c8388a27147e413c76e8edf159638a45b38b1717aa23fc6538dd9232e36d447280a7211a38c471c89b313a641245118a3b209a3b6c6d48ac715c62bdc5868d0903fe3b3411491009b471e8c3cd90c71c221e7c0ba8173145e29bc8db879921820f9c3d686f70de61b94376816902da3a6c27384e11732256c4988b170f562f5436a8be71f4e277c4d58aa31b4646fc3ab913d17be37fc7468dad0f522bac30982670d1246ec74c91e71d6a339459b8b8b0102021c0cd9095014a239c4c98c931d1e3b4c087814b0a76270c6ba8e031b0a40c428d903d1e0a1edc48c8d891f0e48128dfc79909ce13843d686d51dee192480386550ca21a3c05280ab0f5236047468e8f010e3a6423f90eb21c6426420491c19c0614ea6d1ca6f1492277c4d5879b1f4e372c71b92031b76256c71f898d134e26ec81f879f02ea285c843907702e21e8c86083e709c22e64863816d02d22c5c3d58bd50f5a1b545f38aa311fe321c6528cab194e37645c48917227e38cc71e898b134626dc4eb9071144e28fc8278edd1dbe368c8e08b690eae39dc86b91bf227a2f7c6ff8e8d1b5a1ea457582672376479c59b8acb0102021c041819b1c52239c4c98db51f2243fc8808cd9040207fc6c18e6322de0d144e28dc10f6a313470f513d8f3e1e8c1f3913d0f5946fe0ba8a1702e22c5c3d587a3154604340a59037138637fc4e887a915d641248dd91e714462b2c0cd8a3b1c52264c8268db5133a3b6c4d98da9139a2b1c7218ae3143e46fc51b921aa38305d427384e10f5a3bdc32490070caa1a3c05591c10f523a34043819d1d32435c84d8efb0e261c4481890e29a4328bc537918f0f463e6486083e7236a1e6c8db87990f5a1bdc37986e50dda431c0b4816d1c221de43b48e9b09c2277c4d58fa71b9638dc90189311b76256c71f898d134e26ec81f8c0b183e394c64c8fb920a62e64524879f162e1eac5ea86d5154623fc50a908720ee348464a80651ada32946558dd918862e2448b8b690eae44fc73b8e331e62381471e80871bd6262c4738995134642344ce89b71c6226cc4eb8eef13a641c48239049144e390c5118a3f143e28ec8278a37209a3b748428edb1dbe41fc6d48da31b4e2b345648ae31c8236d48df913da27a44da8dfc3e717321eac5f38bdf1bfe3a346d687a915d6099c57b8b37237d310e3d58c9500ca35b46ec8ca71956375c3cd91dd0f2e2854517879909ce13846058c1f1ca63ee48298a490f3e256c4988b1717aa1eb436a8be71f4e277c90189ab11fe3bdc32490070caa1944347868716ce246489c90eb0f522bac6c08b391d1a2e2c8dd921721fe3db48cb88e51e62344c76490df014e0f1c6f58c7118863a3c5ee8995025614ec6d681310a0e10248968d85207a37e46b781ff15aa44046e0825f138a05143da51979356372c71b92031b7638fc4c689a7137640fc84390770f5646ec7758919227e38cc71e898b134626dc4eb9071144e28fc8278edd1dbe2b2c7148b171b6a2f5447f8081010e020c473908d1c6238e44d989d32092288c51d904d1db636a45638ae315ee2c3468481ff2202097c3da8145138a27347218a1f146e421483f8da7232e36b45ee917b0e261c44818857921c5342673189c5139a390c50f8a37210a41fc6d391971b5a2f748bd8e1b9b2a40da90bcc9501fa04340c59037242d35b63cf90951ad9485e6458ca5242e4272690d1dd0f2e1de43cf87991a02382c7308c87194a03f40868df906be449469087571cee3cc470290d7010637ac666812a9a43139c27087690f5a1b5477b8649200e1a3c0558d212382426c74680871c06426470d859721c53a6e3cf87990f561b548d187a91d323c7c80387570d2e1a6c73b82671a8e426c7f990bd1ff2365c84985f308261044880853b23e237ac7704d6d9e620dc46bf51b78f461eb437987ab0daa1bb437280df00d646dc16582c5059e38443cf90950156479c0568ef70f52))) (q (q (ReplayFast.packedGroup 6 0x1e5c2188dcd1bae1e7403a90d9219a06b40a18f6d069a39bc6cf8d850a0e42c47ce85eb232d43663cb84311b9a375c7808151030a3e7486c85eb1df137fe6eb8db49e431e8430e90f5220634142588f211a11476630e86d9009244e43cb84a7096234242188f219e4234ec8554c698f461eb4863879921860fbc1f290f30156029463481c30f3e1bb43d98fe923b131ee6c486d900921e5c28385349b131ecc6c28f091b1131a674787ad0dee1bd43d98fe90f4232f43b18ea10f4231a430e87b30f3a3b4c7308f010216317c85281990f2e31ec7659023096234246e68dff1f2143ce3d1918f218e430c1f287b31fd20fbc8798dd7237e36d26c4c73b1f1d46fe3d187ad218e463c3d587a90f3a332c74c4f919a763e72665c1c31bb61e7a6dac7b30f4232f43d987a10ec61e643d587ad0dee1bb437a879d1b6a408c864810d1cc6440c3928d089b6b1ecc3d087630f5a44e43928d08a1e71e8c3d686ed21860f943d990c71fd202ac87981c30f3e47663ce838723b23982879c6ed0f661e8465e8ea121e534263d984a71fe63a1c892d02b24073d7438e869ca1e71e843ce8e61214a06648795017a02e3c443cd503da07a100470f4dff88fe34f48cb513d8f3a041c7694eb7957e17b456050fda1fa200475b51979d0e3c8434e4da396022bfc12282390f69348618f8d82a3831e740818ed2a19700ac86550178f46405c0b587ad2066040c3ce50df86da3cc2871c6c70d9a361265fc9951bd6264a6f6cded0f3d320656a821915a537b61b680851bda029a86bc6230c3a47fc3d4509999ca1ea2897d03d0806387a7d3cf67216d3c068c5850f0f3540c678c87f101a9439690b80d4a16f3cfc3ea90b69f3314fc29a86cd1d0535ce6bf81791cc1324e33d8d8ca02f1e748da90171925486676a874d234a043c3cb85351fcb10c474787a921970a9c052501780d61e8c6f18ed50e4a1c8c3a3874d0e4e037c8c787ab202e432c860838d1e2202943cd8e8f021e14d2865c06b01be432c3cd86eb1fca486429a8e831d1e1e7c0cc80aca19701ac06f90cb1ae60b141678f990f3d405e3d180df218e430c1f2838d0f66405c7f4879f23b23ffa649c7a301be46d40358e8121820e1c1f287b3218e3c443cd8d730f3e32f48e15217858a0b3c6bf4e818f46037c0358e812186463c3d59217058a0b3c7cc879f1ae61e6c37a87ac9ae71eb436a8d72a42f432c3cd86f50f594866739853d07163f92865c06b01be432c02687ad1e32035436a87f1239635cc3cf51cba122073c8fc4f0da1464082865ce611c160e2c08780a51d1e4052740c0df070e0f941c68e610f661eb480b80ab1fd21b543cf872f1d0239fc3ae4d73a3a239cc29e838b23163b4a7ccc06b1be642546bf80ab0716483a707cddb0f59463e37987aca36b1e748da87a3231e383c7cc8d7301be1e6407480eb0e4e1e6c0b58103234a3b547b687971bae026c04e90bd1b9a115486490cb0f5a1eac124824b066e31d48d18f0d21121ea27ccd18f0f463e6491090c69c1f463c3d18f991c1e03ac6b991cb0f5947366e690bc9c1f463c3d18f992442431a7e9d0950159477e580824315fd34fe84a80aaa31f463c37a87aca31f463c3cd91a50f2e34fc8ef8ddb0f59477e3d180eb23be1e7a69fcf99236a430417a91b51f32463c3cd90c71c223cb43d587ad0dca1b5481d87990e4e1e7c8e186f7218246943cb87710e4a1c8c69f91a709ce3f4c8fd87551aea380c6f58d851c1e345c68d8d190a0e05bc8e692190c26485a707c79f0e4e378c7b68e05192a04341b78e0ea42f1eb436a8e030e4e1e7c8e186e50dee1dc4391869d1d1a34b490b8d71201e05bc0ba8c931b0945ae283916b21ea43946949030a42f1c9c3cf920f1bc63db464a92171ad9351668b8c939a3648627e9c7ad0dca1b5481d87990e4e1e7c8e186f7234a1e5c3b887231dee3f4c3478c931ce6378c7b68e8d1bd6325490b90951d91469e3cc87ad0daa1b943928723234e36fc7f986970d36461438e86211a8a380c782851b21c314a46c24d459a8a351c3cc84ab094243846c2850722d614ec2148f011b1e16548728405080e42f269fc7990f5a1b54372879f234a1e5c3b887250e461ecc69f84e119263e9c7a48e77239a44ba7d3c7ad0d3a3a3433987891d0e3c248f68ff30af216ca649c79909c21eb436a87710e463f4c803868f1bc63a346eb916d21d6326622491e89a7f1e6436a91a50f2e1dc43928723234e34fc8fd503b8e4e1e7c907872300d60b141678ed5212a35fc08780ad207637b67478ded1de546de472848b11cd463e8c786f50f59463e8c787a31f3246d43cd87ad0de61eac8db8c9901d603a48d187a91d32324c6ed879e9b7f1e648038f1e99271e6c07480dd0daa324c3d0816f1b7e19443a94e9b9aaa4782649c79b0de61eac07480eb23461ea474c87990daa3c7c80387529a0342547704c99a36a3e648c7879b236e1e8c86390c11c220f9c64c879f0f4205bc7978cab2386340464980651ad932668da8f990f46463c3cd91b70f32431c708877921820f9c3cf816d02d232643d686f30f561bb437286f70ed23a6c27084e71f4e16840b785a523ba1e5c6808dd7192a019489c90eb1ada32946558ca7038204ec09f814102963d8c84c87571cee3cc470290d70102020c66687b51b06320465f9100a133) (ReplayFast.packedGroup 6 0x1e643d180dd01d60a9c01583290f36488408181370f5a1bcc37b8de10f5648248668ff91d3231c46eb80a92382382c62f819f188a3de40d6879f1aaa383484d81831b321234894808aa19746d48b490170f46488486390c307ca1ecc7f4879b231e1ea48658dd71f6636d43d4802b0f464884194879b0f3a040c09b82a7231e431c05387ab038e071491187ad188a0d048d591171bc13c563cb8dd71e29481634c88250d35370685e8cf9217d45a68b487a31b8203a407591a30f59469e2838f089e831e6c024909ea2d345a437a87ac999733ac3db4e279d321eaa8b4d1690f3931de3cb8c770f3545a68da87a322d21ecc1f287a90f5a1bcc3d5879b054e3a6471387a10392332c7a08ddb0f3d3d068ea8f4106ce0c741c74ccb8f361bcc3d58e99069e376c6654e278f46370407590170f3203a43d491b50f5a1bcc3d5879b1d323c7c8b48e271bb61ecc1f2879f1e460d9c803869b0cee33146cb8ff2998b1e7c17582e91989389e3d487ad0de61eac3d1879b1d3245a43d981cd1bb61e7a665c7b30f4207241f2879f1e4605bc1b38f2f1e6232bc84a5169a2d21e7269cc4a71a723fcc74391830e3a332a8b4d1b50f461e6c80b8dc122d21ea43d686f30f5603a407580e71d32389c8628169234e48146ed917ca40b1e6c3d086f30f563a6437b8ddb06fe1e7c0b79204a34f1e6c3d486f30f563a648d38cbc9c4f1e8c6e080eb202e03a43d491b50f5a1bcc3d5879b1d3245a4713879b070e1ea437987ab1d32376c8be4e278f36469c65e4ccb9a823e028b0c0fd22c145a63d687a301d203ac3ce87a90de61eac3cd87990f463a6478f916919961e828b4ccbd094e45a28e9c7a102fa474a8eccae315ee3bc46c38b9915be47645798b0115fe2c3c1218ee51b062d048b78e269a731a5c7ab8d391fe5428e84881c3214547665cc91d89b8337043cd86f50f593d063d08c7b02de3d02750c1411f6931ee19d8c7aa40b48147984dc19b821e7286acad510062b4a8fac4e723e9467e55f820b1581465630e8e8c9b8346d43d68dc10db246548e8919f054a39ca63cc0651c16317c055519fa36a1e8c3d6919523a2370436c86ed231e1eac37b86f50c3a3a348cf87b307ca31e429b50379fe643aa63cc7b31d1e10c48b58797052e0aac14e806f0092042c8ee869d015a42bc7038ed318be082463c837d1afe40dc17490d4a33f1eb436c861d1d1a3c248cf8ea1197a1e84813843122d61e5c1c280490216477486081ad21fd467e8cf853508621e5c6f6c06f1e2b042c769519fa316141c8cf8ed2a32b46d43d187ad0f3e470c3d9919507de0a9478a90c0a2d73a3c218919f0149470e3d183e5242707348605195a36a1eb46e086d90c3a3a3480b87990dda3c248ca82ab0d3a1e243bf867b0f3e3c2436c8f79242601bc3cb8431204d484e7698e61021605bc9098796a433070c86051959b821eb436c919500de1e5c2189026a32b029474790269b8337043ce4e2795b2389c5779055161646526e0c7ad231e1eac3d48e991bb637027c8c7f3038143ce48c84b3122d37063cf8dc1236a1e8c80b87ad21e605b40b4918f0f523e4486083e52432019403a86f70f5631ec3d986e50dda470c65e916b1ec605bc78081550296070436a82a70f5637b46bf909d195632cc3878f0f216945ae3d686d522d5362e4ca8da1132545ae3cc87b3197a1d8c3d6879f243201d437b87ab18f63a6437286ed22d63a3431086131b1636846fd8f9702ea3d246c285071a893d2630986210f3235d42948f491e0a3c7a7cbcdfb0c2618843cc8f6d1c0a3c0473b8f971e923c7c2ca8f051a8a43826c5c2a71ce545ae3b1879f0dee31ec74c8799054e1b94376871d0e1a1c2c3878f090a0e37b484e817522d63514273844f085a362a8b5c1750a0e1e6429d8429085a3c148b58f1f1a0e47e284ec79f213a0dac7028da1234137068da87a321e63e4486083e50f663a8465e91c2a4331ecc15386f70156481490c816f1cc148663d987a1243232f2902cea1069e32f484a87a102de3ed4797814d1956353a7c8c7a90f46463c7c881cd0f3a1eb43cf87ab1bb63a628dfc9c51cc6270a7c8c79d236a1e8c3d687a9054e463c3d58f150f3e376c74c4f0da1fe3abc09d8d829e2b1e740e190910f663fa437286ed23363c5438d8f0d1ce53c563a38f149e432e245c590b185d60ba46bf50a39e1a428c78a8d099aea361263dc323069a043476651d99b0e45428e1c7a10f3a1e8c0e190c1070e470a8e5c8e5010e239a879d1b50f46430c1f287b307de405c3cc90f305561eb415387a90c3a1a5c1c290c71fd2463c3d591cb0f3e476463d879700de1e7263dc7a90c3a1a7436c87b3086242ac2f58e8718f61e843b18d090ae23b2a63dc6f70dea31ec85890c8a3b31ea436c879d1da63c0408587971fca14d28e5c6f70dda1bd43d486d90f663fa484881c323361e843ce91cb1bae01bc8ec879720464324218810d1cc63c828e5c1c30f4242443d98fe90f3a3b4c7308f010216472c3cb8d09097612f47f28f90a32f2c044028afe98d319ec2708698a1e71e8c8da90c721860f943d98fe9202e1e641f787ad231e1bd437b87ab21e631a46ff81c30f3e31ec86490b10f2e01bc3ce50b19e021b64218853498f747446eb861d0dca1bdc37686f50f6601243cb843118f61d8c3b0913921b3)) (q (ReplayFast.packedGroup 6 0x48243ce4c6d98da360a6e4d0fb1d121a6a6e2cdd7238142960bd90a50f4138de6e58e37135637144c987fb132936ee75b8dbb126624c46e48e2ca32f2c548cb8b169c232d9c32e8b68a0071eb437b8bd49b97372c7a4c9811e02260a75bc8651d6e1ea421d88629d6f219401788629b8b26946e24e2da27e38b28ddd1bb1d6e1ea2706c3531c1946fe8d791bf0f4147de7848e8c98931eb437a87ad0de61eac36a8c490f3605ac8fb879f0f5a3d248e887751e8e01348018e1122d201ac8d591d70a6e39cc3cb8e8f1e360a5c7c180ad1c0e317490b4f498f5a1b547a48c490f3605ac8fb879f0f5a3874801806b1da646ae780810b235614d270ec79b23ee1e7c624816b0f5a400c8fb879f189205ac7084f498f361eb436a8c4902d647dc3cf87ad20063de470851f78f5a1bd43d686d523ee1eb47a48d790f3631240b586f71c3a1bb43b886f30f5647ec85c8ff11d0142e63d5804d212243046f9806b2172483c90b50b982d605b40b490b9190e478c7808ed2a3f71b543a987590cb647ec0358ef71aea33a270ec7ad0daa31243cd816b1e9235e43d686f723ee38741a686f30dda3d1c84887ab218201348188ff1220e3cac8138e671b0a367c6ba8d711e1a1e843b18f1306ce39948be8cd902e2360a818c7ad0de61eac02691f71e92424486086ed069a0d3c624816b02da05a46bc86f71be601ac85c9031242e3a3c0b9807d0a6e45f41be80aaa1731eac85c8f190f523c6c29b90271b0a35c48ca511782e6445a70ec79b1c3a31243d6806b1e7636d27a4c06b0f5a1bd47a4879b1f2e1eb436a8f2b1da53d267cb8f791c393a0636a865b220e409c684cd090eb938763d687270daa196c3a94f978f5a1bd403587ad18921e6c0b58f9720623a3c70e8f790daa14d47808ed29c3b31243cd806b1f2e40c474787ad0daa3cec80a8f011da540c681880ac9e771c9c3a98ef7015640c6042807d242e3cb43d54f97a3ee3e5c8608c490f3605ac03587ad20623de437987ab009a3c6478d86d50a6a3c047694f1b9d1e3f940528e99054a0aac3d484e91e35478e0b590151fa63a3c14e80a4a06331243cd806b0f5a1b546da86f30dda1b943d5804d2062478c7808ed2a3c705ac8fd90151d1e029477b875322e6478c6f14db582d61b540b681690dee1c9c6da87531dee02ac0528e8f202a359c8af88270c3a1eac3d4804d1e7647fa7cbcc4903c61e6c0b5806b0f5a3e5c70e8f0100d63b4c1a88e809c3b31243d6806b1f2e40547478fe5014a02b43cb838b033238727cbc1cd1fce05ac36a8f971d1e40548138d670dca453a7cbc0a5015a3bdc0cc8de30ea536e66dc87969d4f3a0c7534f0f957e0814560517d9d0645f2883c53d0a6e475c7808797008a441a84ec58722fb3684702511780fa3cc28d5cfe50f2d36d639390271d1e029477b912987161d4a706c109064e3b328fbc7ad0daa47da69cc0771da53fc6026842f1fe2441a801c6f50f361bcc3d5804d23a214dc7959106a3ef1eb437a879b23ee400c795806b1da5441e21b87a9085e441a8fbcc49244247da8c7c71d231d47de3d686d523ed3f8662d8f30a3ef1eb48fb91938dea1e6a8fbd0030f5a1bb437291f70f5210dc29b90271b0a35c430e8e8ca20f1e5c03b8ccaa3ef01ac8fb87ad0de61eac02686ed0dca400c7958ccb204e14dc6c28d75070e1d528fbc65b2005332e21c842f20771e5c857c201215d48766f5853c9e873d0c40090b4a173353c8f350039892488480187ad070e0e3436a90b8a007400c3d686d50ea61ddc62492210f5a1bd43cd8e110f3e1b54801816d0de61eac02681690dca1bb403586f703c207bc7888f47243a1c9c81d8ed5234a378c90780d52062462c3cb91fd196a1eb46658eb50f52187421891f71d19332e3d580ab014a425486b8e8f230e42cc10390aaa43b3c447a38778a00731243d686f50f3601ac80182ab243a029285cc06b014a3a3c9118534a43b3a3c1c392232029400e62487ad0dea1e6c91086e50dda01ac77b86d5014a3a3c80a8e73204e3c046c28ed520053126624921d0f59346e2778696a43b1bdc37a9033188a1e6c90e918b1dd21e5a8a7d14f0f65345e68b8d1b1a32146c85c8ccb220d473e3d991cf232548268528e0a988b1bd43cd81032065312662486f50f59436677b80a4989331243cd810320661eb2664ccc91c093f4e29e85351d063a3c7e9879ea4473c047694dff82ea39828c4cfe70dca428a624c06b0f5a1b5437a86f70de61bb437290330f3648743d58f01009a1e5c7bf853d1bb63f94747879f014a02b477b807d010a45cc3a992171b0a1dc46f1903118913f9e7af8fe69ac335848c44fe9886242aa7d9c2030f513d6e1688f5aa31f1e0c34e50cb8c1e19e434e4d21864a34828dac79b066e05048114f119e221e8c8da80eb01d2432c8d187aca36b46d43ce5017864a0c7c73751b5a36a405c8b490cb0f4648848c790c307ca431c7d9879b0f560d049108103219a3d043d68de10f663fa437286ed0c3a1e646ff81c3244606b40d9879f1ef23d5474187611bae436489c4dff8f661e843b18f791bfe4702865c7a322d2488480b8799236a1ea415390cb01d603a406e80e7188a43141f287ad0dee48247f0879c9f5f3ebc87e4fe18de61eac3d987a900561e6c9108de11fc23a647fc8763197a121469c4c458f3a) (ReplayFast.packedGroup 6 0x3d4619e82c91ea1497e34a806b0f323dbc6eb90bd00de1e5c3d68613089233d43cd80e924be498465690c2a4c71a540358dd7217a019465880751afe1a443d692630f3e070c626871f1cee0db43aa52638d2a01ac3cc8f6f00de1e5c3d68613089233d43cd80e924be498465690c2a4c317942df8fa10daa475a92fc0e924be05ac0fd8fe70bc932b634a8f6f0f3601bc3cb816b0daa47448eb4cb180d61e6403787971bae1a540748cb1217a373422a87ab0f5a0b0430e86230f520a8417d8cad1a2e42d2658c68b0d220fbc1f387ad19621e7c38e871f1efa1dc43a94cb187da0f9c3d9869500d61eb430c8d171bae1a2c38e8cb10ec632f47c087250e5a3a42658c06b0f323dbc3cd87ab05ea0be403787971bae1e840e1816f1e3e3fe475e90b519623cba6e1c4551b861e6a8d8c61d0f51461e14d82cf230d462e8c591b10f3535e66bc8778a4bf1e8c0b58e9ea44b0d54912513d8f3a01bc89e525d95b23bb457a8b08a43348643d14ef58cb23bd28b4c0b722d1496e30c8696a4b3070c863500b83860724805879e9e0f196c3a950d9a142125c74790d89d931e7c76487fd1e0d43e63cf8e051eca3ac429e4e079c0e1f1487c5257a14203a472c5255a3561eaa929c2c30f553f8e3648fe2a4a337340b2524f8daa1d627a0cf410f5545ee6578c9d22f549363ac924b8b0214f2924d0a122fd491e06f8e5a9cf7078c73d8e08a21b42840f3910c9993336466452459efe1b542888da123ad3ade6e6804d1d6e42f2859c2992165490e27185e49e8700ac05451c58f66411483691c499ab1eac66a8cdd1e85450e2269142999b33343d14c89991e32247479168a48305ac72c523fa22a336c797523d9f6a32d488a523b95d643545745239a3a21e7a918d2310f4148de6d0853e9f0b1e647c29217059e019c7d352358d123a32919d0a10bb23f9c86050098f421da480452318ec616e4765522f82de3cba8cac07b232948b63d180eb19993ace38386111d1948a6914807500ca425475980a6a28f0e4c1cc9146a457331c6398d82a4530294056807d1d65400e7749002a44f32c485a5225853601d416691869d0b46f48d98d80a42b3be40e19114a4270f8c9094ccb99961ea26e1c33d0f5545a60568c9b22f540be011902f22d1345e37b87aca2d300847478534a1b7444486d836f22d13f667ec8be09a23344468b4d459a22351286bc61921ad3fd67fa87989b97372c4de51e39b9626ea6ddcdbb23c546c628a8797022a1e72850c0e30f3213ac07587a2a2ef11fc8bb509d9cee4272786cf0d0f3531e663c879ca32317048c84e759cea1e7277ecefd0f4537fe3938dfea2d710dc8b55161a2c21e727b7c06b1edd3fb67f6879c9fcb10bc7f251dda3ba1e72733c6f51ccd476639391d89c1b0ce470650b7a16e1e628a2d18b22893f1e7e387aca25f44bc3cb4c478f4207241ca8fb4a35b1d8c7654fe195de2bc47f08aea9caf16e489a4f359a821d6274bc66f1d2d37f608287969f8b467c7e287aa99ef13a434b4f9d9ace35947ce51278f32139485e4c7d9fba2e82890d121054a1c9c15087a91bdf1b6c3a9513b9e8e1de277dc7a309de396270dce1b1df544d63d98f5f1cbd3a2e50a90a5142d3e9e7d387989937029464d80ac989b1e7c0b78c4ca1df43bc74590f09fc32ba486a8e2298c7318c7f0500186e2397a67cccf9200140d67289051167e393e7768e4f232e2c1270cc107022a14f28b3d1670f3d37163938dc4a2f7316c6bf4d4d9ad634446c250efa1de35348784ccd82d6430a668ccd1199a39926b7c79909d242f26fcd0951d6a029a896ce8f014d44de48c891721e63d643d04c43973a41ce8398be29def239403f88e69c7b38f477b521b81be03ac85f4c4da12a3cc2654cca9194a3c8a8a5ce8f014942ae855914b2343082c3cb50e18aaa14f282ac9c50a8e270a828cb4120a241e482a4f97869e35fa6dac4831b013cee0bc8e0aa37719243288d80a3cb47943bc50378f32426c81b519fa33e46ec3cb519580d235fa82acb9f20a945f62748696a20f27144e1854702921e82818ceb1132533a60e181fa9e03375c7808ed29c7f18743d6503f8c461eb2771c5b50b721e7c1b387b29d6f12043cc4cd998e23362773cee70f32426c85e519da17e37048ce51d99f3e0e243a95003814a3a3c7bf4d398f3a042c69c4e119c22400c8ec5151a00638448a8520b9c22400c9054fdb9c223f6a83dce1120f53d267a48eb71dc541be75b8f4920dd3f3e7a48eb71f9d38de71b903e9faf38dc7eb508d9d6e4232625ceb718953e4e75b8f92a0d73adc8354dbd9d6e36f271ccf491c7136ee6dd8e3ea27f3adc89f50519c224142825d00320953bbe7a48eeea0ab400c82a5073a00641ca7ecd0031fb1410e7089042a0f3384483c4fdd9c223f72712ceb71e9238927eaceb71e923f5277bcf491315478e7a4898c9b97372c4d34d399a721e72851cfe71d06428c3cf4e818dea1bdc86450b99bae3b4a8fdce7707021d528cec6971eae1a64328919c9cf73d7c3d985c10b721e7c73d87a09c3b3a0c6f58e009fd31ea42f38fe8a2bf359c8af4c5d9d1e008429b4e918f323fcc87d4ddd8f3601246ee514b8f5210c48a54cd999b23a427c1c79d06963db278dcfa121d944163d09103104244128d5cdcd08b643228b4c3911b0538b610b90dca413))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca2670d2b91c753e4e7c98ce120d54b6e96d9288a1bf021486f4ef19de236448cb8b0ca59f1eac58b92cea36f46dc6c088e5091a239a943c7810d3139364e68e429c9f36947e28af516162c147278e4d250e4a4c7ee52e385ea2e62957cae31b4e390495752e18d9e358c3ac52118daa484296fc7ad0dea1e6a84ccef50caa426294cce2925314aae3d08a6f254641fc95552dd8dea1e6a96dcedd1dbd4b1e963907ea2ab462c29f4e75820639d273ecd851cfa455296cc79d021a4b5e1a98ed2a5ab1eb437a879aa05b1e743cf816f03a649dc7988e05222e0d3c816839d1ad93e9e3ce9277069e1bcc7d387aaa5871eb436c861d25864afc8b59020a5a739b46c1839b1f6938463cd810b1c2140ee37991d10f5614f48eb853723161e5c74780452075482e5718adf15f2482a857c023215d408674690270a6e35dc3769020a22f445c3cf4c638f3e42dc78c8c63242e0b3c16282971a7d4b463259182a4171eac8c3920a9a37186468d50ad8f562c5c6d190509ccf1bcc73387ab036a42da7d3cdf31f4d482e58b8ef11a0636b43d58f21241538ce7198f0ea1a7434c40d90aca59f37648284e35989638d2966ccdd1b054b2e7b987b2a5933ad47a1520b9972482c6c1529fa53e3bba963d085258b27347218a369def239447380891ded3a861cb8ea0a58742dc37987aaa58339a43a952bf852e0a747b34fbba56a360277bc8e511ce46dc77b8fba9e9341d47a49080a57b3c3c71ace331c6a24cc95dd0f321193bb67769286a57338c477752b7804e379a95ac7610ef14ab66578c631afd47168e287ac99732c5c3d58cb923be340c95652b39aee4082958d05d25494a8695087a2a55738ec6d3908b252a420456f907525554abe94a8adf25554ab68288daca5572be4639cda515ea3f1481acb0f1b2240d26cecd9d1b0531c66388c731f694aa67269292a54f3b6c952cda925154a8e4e2918d13854a862778e589c87390c94b529b9b52369c945929aa53f42347184cb5995e32d489a529d9b4e4a5294dd29520a145c68b88916a533411c7219297146e421482e8da92516414494a8da7210f41fc83e8a6f210246bc7a4ce3b2115381e70387969c23010c8644e3d9d0615027f0c6d51e0d3f167e28fe09e1f3c3c71e525fa4be3842905d25f24153a2e7458f0f1e9141be787906e9f9f3c3c7e74e4ba4be392a718cf0f1c6141667e290589c473f147114da59f8a3692821d25f208538967458f0f1c493bae7e28eea9fab3c3c7458fd4a1173a2c8454fd79fae3a2c84350679d163f5c83352979d16287a94acfc515894a4e92f8b3c9b97372c4ea4dbb9b76268a948cdcb13ad4a3e7458a22a51b3a2c513528b9f8a2b1a944cfc515954a1e92f8b3ea50b497c5a052619b7626828e2cbe72389467e5798ad9161e467a8b8c91922e24982941cf7f0daa12543a9525d8daa3d1487c4d518d323d5c6a88d80a2a33b8c73687a0a03b019480e5051a4be2b8c56f8af9161a3b946c8905122a22cfc91d925ca5031e6c0818e6ea4ff0d9c702527d82de49ee3ce806b1c1537be32a8deea4f33d84884527782de37527a9c6f11ea53f061b68df3010a42848848f611f813f367e68e049e3b195478e52759d1e02a2939cb991b0e40d2938c8e50fd6239a818d0311329478e85084ef1be63e1271bcad9233f2bbc81ad25f2069371e27485e498c31e8c0b590c6a06b2c2c81a51379d1e40526e7cdcf0f3d387e6de908d1c3e246448b913718c2371c3cc50fda1fa1ea27ebcdcb1fae467c3d08e3720aa277a8cfcdcb1fae38dc8d789dc9b9736ec6e589a1233e1e7c8f18f899e9a26aa8cfcdbb1b963e8c4d04e8b9d161e727e2cfc50f52467c7c487aa9faf27547eb526fa3163c32936c26104d21ed2738c79b009239c26ddcdbb1e1f2574850895a9f133e247878796a4d731dc6c152699b323fca8dcd1b90f2d499e36a87aca4cb19543a951ad8f42171c8d64cad97123a5c5c5526189721e82800c9dd235e273286acae315ee2be457490d515b9310e51d904c9fbb41e47ee8b9f18853d466eb8ed2a34317b48d04f8b8f3a05bc7c5525f967240fc59b4d4b9a961e728fdcfe721223a52684cc9d1afd46c619491b09a97352c15087a90c3a1eb26a5cd4b0f59400e3aa8ed70b02498e8c5853c9963462c76a4d4b9a9632c434880e90c3a18643d487ab24c61b5437a879b1d323b5c8c59002a4c7498c37a879aa4c71b540818ed69bef0b0416e82fa9a971eb430e87a901d232c46a58df70e4e1bd43cd86190f563a6434a92631fca1b94376871f0d22409c68491d6a4c748849314df781d2352c34a8df72442498e86181fb1fce17926fbc2a5196203a43d6861d0c321ea43d586f50f363a64801918b1da53f0e3cf8b0115fe477c11c82451b063f0c68951b1a3621eb26a5ccb10d161a4434a80e907da0fbc1f382f50f5a1ecc6a587a10daa37dc3cf816f1bc61d4a6a5cd4b18921e626a5c7b30ec618743d48cbd0e4a345c624871d1fea352c7c04cb18d221a546eb806b00ea01946588d7f1b32498c1f683ef07ce1eb43d991fb0f4232f43928e90a3f71b546fb879f038647ec626526380ca01d46588d7f1b3201ac3cc806f0f2e375c34886951ede1e6c93187a1217a3a446e684550f561eb430e87a924be1e7c392909304063d4465e919b0ef21ecc7a38f712001) (q (ReplayFast.packedGroup 6 0xa9c8c58ec90f5237ac36c853aa4c707b46244ce98dea1e6a733c79d0f46037c6244f5593562734823918720624ae266ac7ab19aa0cdc811523fa5421e7491f85b51c1217948508c48a47f1e743d180df1891442e274910aa4bf1ecc92f91c49f1f3c243af8f8ea5434a843d6879d0f4201ac91f86f524421e6c0818f551cb242847334d1b853e346a7f8d0b10d3548869108c44a2831ea45758c811c464502950c7ad0f3a1e849508ff10daa33a4931879f02de01ac6ea927d1bc6462c3a987591efe14f486c927919821bb484e5263a5421eb436a903323a2498a674ce370f46037c8614ff1a5421eb43ce87a1247e3fc43cf8ce90de61bd43d5879b009a478c72c4ff18f5a1e847f8879d00d648fc8aa86f30dea1eac3cd9247257d45563d692a1206647448aa4ff18f3a01ac3d087ad1c6e1e749508ff10f3e40640b78eab1cc233041a7923725b93fc63ce92a11fe21eb28b2d0e322c93fc67f89192a5431e7403587a10f3a4a843cf816f0f5a382c730918b0e4e330481686d5247e3dfc29e87530eb2436493c86ed213940b63d6902d0dea1e6a816d23f0f3a1e84950879f02de39841a78e0b19821eb40a5810b0f2e48dc81687b3252e3f9485080df24f23f048a95297a3161e843cf816f252e39ec7b352378f421e7c0b784ef246e3d9c93cc1c324f14a5e29a92970a7d4a863ce806b0f5a4a8436a91d1207614f43d4918b1daa3c72950c7ad0f3a1e84950923f0de6474437a86e50f561e6c02690af24924afe7478fe5014a3a6432e82a50f524afc7bb50af9f3214dc8c586d921c61ea428390aea47f1e743d180df18914a86950923f0f3a07b4624523f8f4638dc91f80df1be948fe3ce87a303be3122674ce3701be33a27b3c79f1c0a1e841b6836b1ece48fc6369114a57f13a485082a7257e1ea485b8f3f0f56010c30a87971fd23f9437486fd212e3a0c7524e4f9c9e36c26c9d0b11b263a5a7cbcd4b0d3d42be8578796a4f71e7493d8ed302e63e5a816c79f06ce40b2821c1291c0931f683c92a918fa410a733c4e91ccd38de71b91970f5a1e7496f806b2036040c73a924725820e14052813520654b0636a92c09c97392c7ed507b9c9641ea821d04320954a469488e489b97372c8385289a52241c26ddcdbb1371498693089b8a50b36ec4db4e39a4c226da718ce311c71394672892849b5736ac9444e499c924a32838d0712519391e723928ea09341249474d118a2e344268ccd191a89399e7338798a3c713a48f14cc99eee1eb2810d0210f594b4e96987a0a1b7436c3d951898dda4622973d2e70f45426632d9098a3f707348fd4cb7996e3322759c6c51d6545fe850917e98af315c644520fa41e1e727adcf5b0f31406e80d90ed1f4e1e7c97387a10f3a01ac71b8eb9248e3fec9618dee9ff71eb43ce806b1f4e1e7c36a903b0f5140b681687a09f4f3e9c8768eb89f4f3e9c3d08ffb0f5a43b480d86f30f56457c8508c630b72442a8afd2df009a1e748cb806b1be63c6416282cf242e34fc1c2920e98c7406c96f879d21da465c03587ad1f4e1e847fd86f30f5601343d988151c12491c9738f6118c53fee3d6879d00d643b471b86d51cb2491c3a98e690d1e43647fd902722bd3e9e3ce91971c6e43b403587ad25be3e3493e918b1ff6396c7d34ffb8daa39647bf90d90ea549de5868ee51c9d461e4e2814713853eee3288fbaa5cf16d4704527da4fa1e728cfc7a915d632048cf5197a1da3a8a726ca37136639326c6cd8d1f41442636685110a6948de8c5810b1e561e5c366842f246d43b680d81f118921e7280dc7a30f3a037c62452978d9a36827f8cc4520661bcc8e8918b0f563fc429f50d595ee43545754e459c8a4a5a8d3c14b222935ae6b591a69d133a246a9901b21d938de71b91090f3a31247045109a142037c8844e379c6e1e748cb92df0e4e39d49738e8f230e49dc3d686d51ff63ae403592470b6a1e8477a853d2316399c8674ef5a3a21eb27fdc06b07ca3fec77a9002a4ef49dc3ce8e371c1207c46245277949228bc7eb91970e4e1e743cf927714de41dc96f8e7513561e8447f91cb1c6a3c3c6dd89b7252237549738e8f00d638dc92380ad0336264c4ce89b313a639249468a3f209e3b7482c9187241e4a4c3cb84310f52029414d8f211fca3b4c8c58ef522e6302c64d8e1f1ca616e47dc8aeb18de04346818db917322f9c3bb8c1f0e46414c8df8dad139a391c9478a3b209a3b6c6d592891c5231245508eb91b5224cc9458e3115c63bbc71d8e45252e28dc842907f2556369c4ef92951bca482a6dcc79d252636e28c3d1870f561bcc3d651878f66465c9738e8f0f3a38dc8c3879f1ffe170496f804d00d6491c6e38c9b1f093ffe3d9879f0e5e17043928ffea30f38dc8cb92e71d1e1e74035872725be37549498f730f2e10c43d491871b8e1c8c8ae91f9248e45a485b52e7a5ce1b543d652e7a5be1c9c73a879d00d614d48c58ed29ceb39d43ce520b8f522bac90552e5a14a3dcc8b34fdda316040c29c52938f3a042c03b8ed2a32f1c9c96f879d1a721e5c0358ed32382462c77487ac9c6f1e743d180df18913b9677292849dbf3b7c94450518e56463281acaef206940f681e8796a3bf477c828516f8cae13947bb4cb995c62bdc7788d031b5a2b7c65c8af31b062c3c8b78e369b2317042f2506b8daa) (ReplayFast.packedGroup 6 0x416c76f8e43146e421482e8fb5253538f63d582c704ca07f47a7528195ea2bcc91d8ad8a02f1db476552418de61eb28eac2c307793dc6950917d0f313eb60328faca42b48543d04e09a35637f622d84551bfa1e6a717c2dd1c5d3d663d1816b218949b61668d7e98cf42947b6529fa27e38cc94289d1209226744d989cd1c8628f48269063148e28e484591cb253d313e840907d25393d263d08a71235e3d2289dc727076244ea67bc61919ed36d623e8db4999710dc6654ea19d421e82792cd311d214b368ca8ed29df33be448b4c7798ee4b347924fb5a0fe421c53892bb25713e967368fa4a50f01d484a523da47a40728acc7ad25421e6427491590bc93de61f780e903f545668ac8f471ef145668ac85b90f4217043cf8f73250e1bd43cd8d171ec21bcc3d592a1069e0d347978fb5189e4544736813923223cc40938c6724da02147ac5159a2b2382494383ef0dca3d841a787b322ca1e7c1b38f791e8e3c8c88b8f70a2b3382494383ef0dea1e6c7b080e922b14a1e37a879b0dda1b9468b8e091ec21bcc3d592a10f320d347bc8f47250e1ecc1f291d50b6a45943d08ddd1bc2490408187971b9a3fe480b92811b8212146cf8cd11aa2361409b871f0a0e00b471e51d59c124a1c3d983e525423de47a386f50f36345c7b086f30f560d3c1a6879f06ce3c8c73291d50f42166c78f90bf0f2e37347df8cd91dc249fc64e81731afe42c479e8698a3ab1e7c2cf816f1f6a475465b92d2a50f3de47a386f50f361bb43728f610de61eac1a685c11ee616e48e992870f021e7c3d08fb50c3a1a6c736814122a21ea432e8d9f1bce38146c28eb119a640e487e4f598f561e647ac8c5b1afe0b046598f7520c94a1e9438f789ca32c247768e5124e62c1475f8c7c9c13382472c4f9982de4b4a704d2a109d21e627d2cfa50f353efe3cd80491f7d440e3d08ff31b021da48814de79b06331c70285c10bc949c6938908ca1ab2b8c86a527fa4fe1e7a8b2c6d50dea4a848b28de70f3238247cc84e9230a1ea41538e8f1a3642f46eb80a503da345c37991d10f5614f48eb8e709a374a848b28f991a3646143d4913108521bcc3d58e990f3944c67cc8cf1254245946f38d1b230a1ea474786f323a21eac29e91d7231610f48dc843f1bae44c48549118a30b1e6427491a29a371bd43cd4de78f32371c2df85bd09d23e642178437086a10ac3cb87a90052379c32f8d1b230a1eac3db90a91fde1bd43cd50a99ade33ac8544fef8f2e375c7f791b89bcf3e6421b87a9085e1e5c3cc86d51bce0c741918dc70b6a1e8437986f50f56345c8e8879b009249bc29e4de7885e1e5c21b87a900521e646f3865b22f93d0668b86f50de63d028b2d2a10f32459492185b50f423e64152879d086e1ea421787970052492468b86f50de61e6c3d58eb71bd23abc1008c7b063a49aa924c42f0f2e042c37a879aa2cb1b543ce82a524ae47447394e0989d2396280fc31d203d3e667cc86f30f561e74704879b0dda47448b285370a0e1b6474c87a89c13141428691649d6f01243cb84e31d6d3bee2dc84e90bc935766ab8d5b1aba3622869c7a90c3a434a94cceeb2531474e7b085c10b72474c3cf522ba4563cc272dc5f121254b0621780290f2d338609f8f86a53f4a7c71d4de9885e10dc3cb87a9005237a288fc9cd257226d28a8c36b22a149e63cf927921f13f467e8911ea10742148418a4921163e8c6704ead83fe3ab268dc65d1a3548863728d84a2ff040c3ce4e719ce21e5a914ce8f2451437e86f879e988b008c6f350d3a1a61ea273ac61d22f9447e610911e9d4f3a9c8b2523f8db214d263ccd7f18f2462c29a4fc58daa395294ccedf2531394e6d690531f71497e92f8e52a38b47147294fb99f72394a822d0451ca54b2613287ab0de61eb2774d18b0206042c77487969b3b36748c64f5b93a24a42703c99d1b7531966328e069cbb39743d6501f8526407a7e5cfcb0f39484e90987a2994737348684c9d993a328c89a4c49a0d2415a950d2a11892037c72c4c498f3a4a846248e58a5434a84850879d18921e8a950c4e90f3a01ac85087ad25423d6c37987aa9eb73d6c37a879aa2f7489484a4caf995e45ec96452a1a5421eb26d2cda51f894a86950923f0dea39d43cd52a18f5a4a843ce8c45247d4a86950917f24414a863ce923f25421c9c3d6806b2581442e1e883d319894a86950879d247e31143d652a187160dfc3ce834f247e4a84910910b0f3605ac72d8efb0f5a1bcc3d5804d1c1216d47b0879f222e49243ce806b1c6e37cc69f9217196a0352885c6f50f59396e3b18f78a44348fc3ce87a324421eb291fd23f1cb6037c91fd23f25421e748858e670f5a1b549738ea31d721e7c03586f30dca1bb43d5804d216e3c6465582cf212a3f4c65891ea9ccf1e6c37a87aca21731243ce523fa47e442c3d68e670f3a1bd468b8e110f2e40cc8c5927aa47f1e7406f8c489ccf1e7473387ad247e33a4931806b1da6462c69c879724f6442e8508e58a4f71e740358fe51efd498e931879ca47f1eb437a879a99d31e7473387ad19d21c9c37987ab24c60d3c37686e5009a1de491f90a11cb148fe91f879f25421d8c3d983671e8e1e7473387ad1d4601ac71b8df324f6442c7af8e57222e4ab4872527b8f3e1e746f9806b216e3c6465592171a7e425493d8c5702e6))) (q (ReplayFast.packedGroup 6 0x7b484c879c98cb07b40b58c651c1e1eb48c5879f192a3d143938f62992b1e7c3d686d523161e747b1816f0e4e1d4c84c87970a22475c6bc8e1c98cb05ac3d68c650daa4a843cc81ed0f3a32543938e5506a644a47a287591c023c1c6e385811ce538063ce879f02de380492290990f2d491640c9244992b462c7b1879f02d61eb436a91d11f9d31960b581ef18ca1ecc3d68c951f061ea436c90210a5e1e741a58fce9f071bcc3d586f51a2e4a847c18798992b1bcc3d586f51a2e4a843cc861d0f523e0e1ca918b0f3a3e0c762834b1e0231ec0bc83bd23aa32542748d7f1ff2407c7864c65a5421e648c5879d1f063dcc6e34c5998b23192894c65d2251326674781350a69378660591c49fcb3f9429a528195be4a02785c16b1e1532ce30e87a89f5f03747d74d199a321e828b8cd3122e143e67a38778a297125432e8dd72295429e95090a70f31497674780309c2f1e748528e169c273d1c7094e159e8e385294dd2bb25353ebe0518fae9a33145c68c4fa59f4a1e6a717ce2f0f6544367b0910c9d673acc3d650a9a54242a26b7d2a11add4af662592bca2e334cc8b851179cee445a66ac6d50ea536760a38d9c9e3b4a843cc51579ade43128bed2a10f3244f48e087971bae362485e4fbb8f3a3eec8be8e4f0f3e455c6e683eb1e3a1ea4950879907c61ecc1db83bb0772335492e90f90de6138425e87ab1966378465b86d51d323a3464c90209c9f0fac1f18e4f0f6543e63ce8fbb25420fac65990991b7e1e5a92ec79d0f423d8c0e1816f23160434750925c99ab455c6e68fbb07d63c743d4917d0f3a4a841f187b307760ee485081e503d61bd4379914519aa427c8648797021a1b547278f450ea61e7c87c8dbf1d39455e7dd83ed07d63c743d4917d0f3a4a843cc83e30f660edc8ab90a1217a42fc3798dd70f563a6472791770f3e12c47e587a0a2af3eec1f5917d25420edc8ab90bd1bae4704769918b0daa14d43a98f871e2d455e7dd83ed07d63c743d483e30f66455c8be906d1b0e1e749508799208a2e645f38c0b076e28bc49884e509d223fc55186d51c9e1d643a992410f3e29246a0865121321a3c3d591cb241e3cf43cb8e8d244a1bd4629901313be3dd46308e8f135637e46a79056a2fb1bd43cd4d559fe63e6a7ddcfbb1aaa1ecc950879922fa0fbc36a8752a2fb1de47a3917d1e2213948f28696a2fb13a48be91e5a3ca1c7c3ae4f7598c2409a972c01f0106029a7ddd2a10f3235543d992b50de61eac3ce865b0caa19443248fbb0ef232f43d486f51e8e1e6c7888e9903d213a478f91db23c233f49728f2e9aab4a843cc86f30f561e741f287ff0ef21bd47a3879b1e3a32cc3d4865d0cb619443248f111d3207c42748f1f1aaa478484d879f1ff2378436a91d11ce532ce36a87529f9f1e748eb853d0f2e462c7e74f8f8a323e3c7414c5ba0220ef28b8d1711e7a1e6294cd05b253140e602486f30f554abe18e83231cd9314e3728c529f0f0e3432e875298a71bb46c2511fa09a418c5248a371f46447c72150ad9b96419c7188dbb13a241245208ea91dd626cc4e68e43147a418476e8edf1c52393451b907f20c64a7476d92a515be42b49408c531f0e40d2664c655199140c653887a1235e372c51f913f1c664a144e890491476418476e8edf11fe419c7548eeb0f3e29248e59031209a423476d8e4d25724a9483f8f49255d466e3d190c32336431a7d7c7a901ce02847d74e4f8e5e493a92cd2590f4539367188e4d21053dae3098f6aa4bf1ea4575925e9f9f01bc7694ea7885e4424753523d829648f282bcb1714e21e848d78dcb147e413c76e8edf189638cc94289d1209228ec8268edb254a43548468e31136627347218a37210a41fc94e8adf25022c3c77290671d523bac5718e410f56366c6ec92cf237636b481e90571f9e41a47a48e4ea22342c48884cd38f3e05bc6b64eb18f163a32821c79f06d6410a651c7a3038640643fb90c69a3f43143fb8c609a771e8c0e690c49b3b04f46ce4d3da2763c4287ac79d02de47728e7d0751c4a43cc53851ef9aaa46ea892d2a123393a4e62f8e929b9f36046a98d551d293be677c89189a9f366c81bc6490ca240da929cdcd1b8611549298d4e9b13370c7d450138f661c047f3877b0f06404c3d090070dda3e6a906d20d0f65461e6eb8dfe9b87114c6e14fa99b9a114c8644d5d8eee379e6f381e91e223d1c3d687ff0f663f9c3cc8d5d1f521c8c39291870e5e404c6c481c31d0e15d46e74d5d83d23c443d68de71fce3d1c3ff8d5d0f321bd48cd81e11a2e1bb437291251b1247bc8e787a11a2a15bc7f9879d21ea34f469d8f41231a347c6519022a39f070c7a38fe70ffe1ecc8e887250e5e473a8f7c6f30f561bb468b879b23de06bc0d890232272375c73051258f6619cc89251878dda1c948c34de78f321ffc3d681e91e223d1c3cf81c31fce1c8c39291878f42481c3728f9aa3371eb41c3872723361ffc3d9872f249d441e88391870f35466e3cf8727076e466a65bc68f1fe9477e3d58b1723bd3cf648c91db122d32763d180e907ce3bf279dc79d00ca3cea707c16b1c1d47be3b886e523dd4aee6258e33133a26cc4e69047235e4ae495d87a0a58b3b6c82e8a6f210a46bc962503595c22b6457b9034a53738e46258e33133a26cc4e99291147e413c7238a3b209a) (q (ReplayFast.packedGroup 6 0x1e847f3879d244a35cc1cc91d51cd60f8c9654c459d1e00ac7bf8f01228a35ba77dc7ad1f060fac9418dc71df6375c622838f1dc61e848a587b30b823f2c3cf514ba5060fac622838f0daa3bec6eb83670f3e47048e88fce988b45643ce4cc98f6644d46648d930f52311434c4efb9cba4a847c18efb0f6646046e3913b1e3a452c771836506fe1e8466490bd0f5237343ce8ecd021a042c73690250f2d3b367c18dcd235605943d58ecd1cd9452e1f5928322961e7277dc3eb25063bec8a5879c9df74a847c191811b8e17043cf8e5d1df61e847f3913b1e3a0db466490bd21f61ea463f879d1ee644548a88c7b021a49528c0c3ed227632cc7f385e4996703a47075283a27617947f3928307da1fb47075283a2761eb49418cb30cba1b543a987551cee17947f38f770d361ea43c387b307c60a6c707809d01321c946c9918119ae4b648b14cb38bca3f9c32e8cb2a5071e7432e913b0f5a17947f3914d0b821ecc1f1928319aa3f1436a8e0f0eaa3f241798e5d0d360ef464887251b254a0e32e8cb2a27713a47c15269a5423e0c6eb901d24d243aa886c7a1072e05048869112a2370f9488d4f0b9e161e8a8a5d159071d361695089309f074a843cc4e279efe338c29e4cf7872a444a817c1c31c1d400682490011c8d39d63968f809fcb1e747b187cb1f95313e3d181c907c6431268fc7a302d6347a91ed23d0f413f568248e4713be41544e64ee9a54213a43cc4d559aaa1e8275dc4e31d763c7477484810f3a3d043cb4ee9a54242f46e6879d1dd23a028efce0f1f761eb28b6d16d1f01467e8cf8d7e995732ac62651079ac648426b9d01d1ae548f63cf816f1ec6398486f923c9ed305e47b4506fa27e38cc942908d1c6226cc4e992b9208e391c51d904d20de391451b908520ba4a949488a3f209e416c76f910723be3f546274cd1936a3e8c95c4d019a021e7a8e7cdbd257238ec8459081239d458e77991631e61383e70781fa98e31e8c0b590c49e6b3cd43a94f659eca1e7c7b0914d0b8231c46684cb39ef232cc34b4f7987de3de40748e0fa1823c763d686d525421e6478e879b0f5a05ac70781ed1fca1e5c73a87a9205e19741508cf71c4e1e72894c727225140be7f287971e3a1e6c0b587ad1c1e07b48178e750f524a843cc81e31f0617643ce8ce51b0a452c393913b0ea6493494187790c9a194c3cf8e9b21f5452e7f2879703da383c78e879b02d6452c73a87a90f3a042c3d6853500523e0c2ec92a118ca14f40f18f51217a373468b86ed23a23cb48ba921d0f5608048dc8ec12202329c8ca8ca1193e3bca6c2cfe50f2e3c743cd879d0216361273ac7ad1cea45ac3ce4e758cba39d479b879d021601bc76a514b9fca1e5c78e879b02d6383c29e87ad0a6a338c70181ed207e452c6a187a92592197473a879d02163252964d16b0f39452e95087991ee213a46e3914b21f635c46b790a91a1633c43db4fe59e3a1e6c0b58e0f0a7a14d46718e0325421e640f68431085a1ea47f2903f25923dc48a584e91b8e42a48538d71247d3f967f28f1d0f3605ac7078535085a14f46718e0325421e642748dc71e3e342c7948c971ae246f43db909b215135c63d686131ae23a32794cf1d0f3607b40b587ad1c1e14d492087ab25421e64274879d1e52326421887a90a7a05a40b682a1225a02946eb8d1723a23fe43cf91ff058248a27f2cf1d0f3605ac3d68e0f0a6a10c43d48f29085a14f46718e0325421e640f781ed1fca45946eb84e91b8e490485490a70f56342c3db86131d1a47443858d2d0f3e1ecc34c879d259237dc9144d4384ca350a817cf1d0f3605ac3d68e0f0daa14f4817879725421e6478e879b02d61eb40b4816d1c1e07b429a8e031e52338c218842d0f52326463c8c550cba0a8466a8f710e4a13a43098c971d0a3c7a62ac79d08621ea489680a518aa375c9294c799c1e3c743cd816b03da1eb481787971e52326429a84310f5205a40b68fe522ca375c8968c550f3a494e03a8f8325421e643d685d9217a47443cf92531bf140be78e879b02d6383c0f687ad1efe1b54817849b0eee31e2817d02f0daa1e74037810b014a3b1432e8ed698f31d4c3ce8f2b1b093c4e3d0879f02de3a8493c4f1d8dea1eb279cc06b1e723dba6b8cd2d0d3148fe68587b6a2d745ac91f4cd19eca360c3cf914d19a132ce1538cb2a2cb197473a4e0f8f5a383c37a879a9c031c9c7b14e0f83de07b40b5816d02d21eb470787a11c021b548b290270a6e35c478e84e90f5a3c7436a92a123163c4c76a87591aea314a789cdd7200e43ea6b8c7ad0daa14dc81387551aea314a8b2c16b03da07bc0b681691c1e38043d686d510321e5c29792a10f42462c3ce8c950cba452c739864d0ca6125c7484c9580de3b5a700c7a11c021ea464a918b22ca408440c87971b0b1e748ac806f1da5459630e87ac9c03462c7008dd70f3a45647694e01854e4a843cc8c951c0245943cf918b0f3a4564769807500de1e5c40c85070a22475c6c28d711bd635d47e38f131db21eac68b8367012a021463c91f1071e13a477d8ca91ff23fda7c1d2a11b8e1e6264ac6d50f59383e0b5918b1c1e459464a879e9c031b943d64c958f3a45647b151658f5a4594632c6e50f5939d69508799054e0a9473a87a89c1f1eb436a918b1c1e3b5c3ce8c6500de1e5a707cc650f2e) (ReplayFast.packedGroup 6 0x3e0a841cd8521053d566c28f54a573361495c4e319b0a38c2719cd851c6545be8b78f829d733ae47c14dc79b8e3e0a804d0091f054676950919c9dcf4a847734db39b663e0a748d2a11d2137269508dc8a2ef45dc7c14c6998d23e0a8fad1f51f0543ce8798f829b834a846e04d199a323e0a6dfd2a11b7d472695091c8a3c347847c15207a40e3e0a84dd09b1f0546668cc8f82a36746cc7c15007a00e3e0a745cd851d1538966c28e249feb4a847fa4f7b9ef63e0a7f9cff31f053fe67fc8f82a4a336cc7c14f1fa5423c7a77fceff1f053c167828f8299db4a846764cd99d723e0a75ecebd1f053b469508ed09a0311247c14ca5889e3e0a87dd2a121f5444e2518f829be337c47c150eba54243aa65ac4e71f0539be22a8f82996f20747c14cc388a63e0a732c4831f0544d62708f82995713947c14f3589d23e0a915c47d1f0545362428f82a28f11fc7c1524589023e0a844d2a105a53c4e2598f829d4312ac7c151d389423e0a6c8c4a51f0533962568f82a2b312bc7c1514989623e0a6dac4a71f053d2e9508f4aa17f4a8485f50bda54242f285dd2a121754b467c1848308fa4b446da517fa2fe040c3ce517f82d645fc8a48e810f594526785914922b21e5c81c87aca2b33e0c240879d22b234f28bfd1491bae47028a4d14922fe1eb40b58ce5218e35bc6e68e8099cb45243d6816b19ca35bc6e68e8099cb4a848a4917f0f5a3c2c0b590c323b2449c6e68e80a3b34a847888de721f14526081879c98cf319c3ce517fa54205ac85090bd1b9a1eb48bf8e809e4b4a846998f249e173c2c1a5879c9e173e0c9508f7f02d63c2c850879d238244f40818dd70f2e362485e4defa54242f26eec33d1bb941568528e609c8b390c72289df20aa38ea65dc7a31d3e46f67dd87ac9d773e0c224844b1d321e6a7cbcf970d3546c67c191b10f363aec3d651b18dea1eb27cfc1c3196538267048f82a2cf341467e9166a2fb1e74081917ca39b4a8476990c91bae47327bfcf831efe13a42f251638f3e42548b14f7f9efe3e7c7f385d923621e748de8727197644a41aa87591cee3c1c6f787a9229247641f181f10f6633943d68d910b723dcc8e987970f3e3a847898e05211249128a4d149228e45343cf909524563bca8ecd1bd0e4e46c47f3879d1a4237bc3d48f7f23b219447cf8f070eb239dc79a83551976176468b8f1d2496061c0c48cab1ee61ecc89a8e651b26330c34c8cb70f4239bc7368cb5222532de7c192a1200e32dc3d64cab9f064a848de879d1fce17648d88f7f23b23e7c3938f35249606240c38def0f523c1c3ac8e7706aa32ec68b8f1d19561ecc89a8e65194a39bc2da90071a0242fc66c92509cdf39dc7328cc3226a3e7c3d081791cda313473791130b02157c657853ca4974a847c1865123ba1e5c78f900723b63cba655cd910b723dcc3d08cab1e5d46f67f391b11a4246f42ec8f7f1e3a492c8ab4d2187da03a47075157a542176468b8f7f1f3e3c7485e90fb228a342c675853d0a6a349c6718cf10f6e455c1f68d70a2af3dfc68b9156a49704cc8be5157a5423f9c70780e9214e342c78e9157228a42a42ec8f9f0a7a14d46938ce319e235c43db51bd8f3a17647bf8f9f1bae3c0476991c1021614f429a87971a4e338c216840d237a1eb28d8d2a10f3a176468b8f1d22b246c48a28f01217949b61de91d524d946c63ce915923621e7c8b08f7f07060fac2ec8fe71f3e492c8a491471a421eb437987ab19661b9437691a3243a1ea48bd8ef2a49746c43cf8f7f07061e748ac8fe7249616e47b99191198e39aa925c79d22b20fac68b83bd23623dfc1c185d91fce1ecc732913505e2492c7b8869b1ba21eac166910aa4974a841c18f9f0caa1ea419192411e261eac6df8e98a3633dfc1c1879d1fce0fac70791591a2e3e7c8a685c1077a44d41778777236219543d483290f5a474429e51b19f3e3dc43ae91b124953dfe68b87ad25423e0c7bf90052276460477d86d523561eac6e392831e3a325c8d187a9256e1e5c7d48f1f217a3b9c6eb802b0902426c3d0879d1f1a366c25a8dc51c1a1e7c79d8e2b221a04dc7278f64a56f4a848d187a91bba4adc2b0919c9eff44ec8c086d523561eac7bf91a30f523a643ce4f7f9f064a8477d86d523ae3c748028fa91b8e44ec7bf85810eb21c9c85c90bc9eff3dfc7c192a10f3e3c748028fa92276460477d8f450daa46ac3d58dc71fce142c3ce90c91bfa4914702816f0f42325c7734dfd9f064b646eb8ff89eff3e0c8c08dc71df61b548eb8d271e3a40147d4913b1efe10b421491bda5423e0c64b8f1f217a467484d8613237940167db8f83254244ec94191811df63d146e386d523561eac8028c9723163dfc29e8d2719c637f46e0919d217e184c31091bd23763b443a94dfd8daa33c46fe5005a542468c3d485c5200a343c68587b30d321a6c78f83e31fea19443cb82cd199137f67c18d710f6e11243cb810b0f3946ae9508f831b8e3c7430c919d0d3245148d58d0f1bfa3dfc29e8d2719c635c48a14f45a5423e0c8c0913b1e3a1eb46e386d51cba3d143d586191f8e467434c8d291a5a45148d58d0f228637f47134f459f064a8489d8efb0f5a3d1473b86d50eaa31148038f1f234a1e5a622cf8325063bec73b8f1d0f5a1b543aa86551cba3d1439387a9188a43f464f8ccf1b8e)))) (q (q (ReplayFast.packedGroup 6 0xd5484a81df249e19741a98e7723ae161c7798f311b42062493a91089cfb3e6439386d50ea547ee3938eb921f21e8c81c91fb0f65409e81391091cf947ee3938eb921f21e8c8fd8cb3039a410a8fdc7a31f3e1e82659c7611d721eb437286ed21f21e8c8a48cb31f3e3e6a659ceb921f21e8c7f38cb29f331e747cc872706963ae28e1d2151e3d3e667cc87b30f3a32bc3d18e290f5634c46998d3723863a1c8fd90c51dfe48143d48cbd0f423f947b1816f0f2e052c7c18f1e997b452465e51fb9f321ecc6988d371d0e1d843ce8caf0f4634cc0e18fe723f61e8480491031eba15fc8a48c67214a34746928d7d1c2e439c0858e610afa33bc3cb8dd722663c7c94c92510ab2052c2a851c38f3a32bc3d1917f2386335485092332432383c80487ad18ce1b548c587ad231214f266ac79d195e1e8c6988d331d2243ec3d091db0386328c8d3cf6302de469a8e1c79d195e1e8c6eb8e611f9642946598fe720113e667cc916123853e663ce872706963ae28e1ce290f5648ec3ce8caf0f4607347bc8caf0f4607343d691c321420d9c71487ab23461ea4153838f063a3e648a48cbd9e3e3a6291dc79d195e1e8c3d691c3214231ec3d480e9234538a637987aca3733dfc0e190c49f7f0fb41f783e7183e3782753ce0f0f4539364d58e4c9e9b26cc4da89ab1e9a4ae28fcc76d23f13ece8a48f829dd31e8c0b5919a9eff3dfc7d650f99f4a3eb28dec9b313a53e3e7c787b29e67042c0378f330332382a91cd189247131ae8269063148e28dc8e592bb1c853ae675c8c6b237a43e478851bd9e1a03a48de8e0f1fce3ba27cfd1bd1f3d31ae3d68d171e1a31ac3cd8fb30f4246c43d191bd1d3e05ac07492190f3e43043728ea70f2e1bcc3d5879d1f7e06b48ee52c1885e10dc3cb87a902164b048dc4e419c8238a491d8ae09f673ecc65e87b29f673ecc78691b119aa32ea7d9cfb31e1a3ba492b8f6124fe457266ac7ad18d61e6c66c816b19aa1b543a9865d1fc21eb436a879d0dca3c3407491df1ce61bb48515039839a32ca66accd50f5a474468b8c6b0f3633640b5879d1e3a1bcc3d586e51e1a43e47888ea70f2e40e47df86d50a6e0a9421b8de90f520c8c100831d258231da66accd91e3a32f43d98f0d0f3e03a48e14f0d9e1a1e8c79a8e589e1b3c3466a8caf0f3933567868f351e3a1de43ce8cd50c92194469387a1228a37048f790bea28b31ac3cd8f351e3a345c87c8dcd228a432484f8fb70f2e3c7c2f291db24ce3f9c926922f0f3d349e68b8c6b1a4e33ea66accd50f5933ee6df8cfb206d3c3687c8f111e1a3f843d64f0da1f23c347889245256a4b42922c7b30f3a31ac3cd8f0d1bae43e478892450f2e042c705922b1cca1de46558d51207e3dec1a7917f2542345c6bc87ad1e5a1bb48b790390e3e1eac3d48f271996316410091d11bd644043cf8ed9194e34247914f0d9e1a31ac3cd917f2542345c87c87790f3a3c446b78cab1b9a43ec675865b0d2e1a6c3048cf51a1a34ac3d587ad0dda45bc38e871f0f523cac63d90c921fe05a49578e630b36363c7fe87b7093a339c29b52af8f361eac3d48c7b0f661e8477e8e6d255e04fc7d74f0d98d643e43bc8f110f3a35bc65590fb19d6196c6e68cab0ec61e843cd917f1a2e1a5c34d86090cf61dfc3c086790f561eb48b7871f0f523cac63d90ff1e1a050c6cf8c53204e3ff46c7ce031b1d4a867dd87aca5a332ac9684d6f9ade4a847884c6b8dea1eb281bd007206e486c84c87969f6743e478851b7a36e472c3cf51a1a3423eca815c6d50f594a1e0529287014d48be2ce922ea2bb1e8c79a8e589b173e8c6c55231a14240ba665c5371c32332a94cd14921d53c0e78187a29887312c719899d257626cc4e992c51c8e310a823cfd7208e391c51d906120be390c51b906325313dce5c58b8905d2361c3d952e5854e4b926ffc7b3195e1c8c3928de31bfe05bc7b987a124623fcc3d9915d0e5a40ac3aa4fa59e6a3dfc72c4f4b9b123d2a6b3cd671aca43428a7c6ed229d49fe1f38e0e9dd33ba42f2504387ce32ca6c5cd8b0f3d39168238e449f5b1e6c37a87ac991b1e746468c8f1f5942f68618d89214242f2892c7370c921d52678ccaf0f393d06657879ca35338ec7c992b89a4f1da43bc4caf995e1e6c6938f351cb245fc67185e50f5a1b548d490211e821e5c78f881919e244928d4cd27195e1e6c79a8e5922fe1eb436a92410f5635c467185e50c3a18843d48e9918f63c7c8eb8e0323521ecc821927f0f4205bc8e8879ea4ff16742cd8f051a3214a462950439ec2410c2da8f050a5649fa821d1d10f421e6c821927f1f4a31ac96951a99a163d843cd85b90b823dcc3d090431f4a39b48c591150a6a45648d44caf8dea1eb2693cd271ef23d8479a85e49a4f3cd472c4ce39e3a39627cccf990f41405e3d09149202d33c66758d710a6a14f46788ce31a16349c3db51278f36360c07e8fa49f07476c88a51cf99861e5a6c2cd85239e3e0a950d2a1224d41be6c2906e9aab35547c14cd19b0a3342726cd851c9936266c48f829b87370c7c14fa99f523e0a77ccef91f0535769508d5c9bcf4a846f3511f9b0a447a856cd85215940de9509036a063361481851dba3b63e0a94dcf831b0a4a6a7dacf831b0a3ed294fcd85253d4aee7c18d852575440e8818f82a42b48547c14f3d9e7a) (q (ReplayFast.packedGroup 6 0x3b4c6338ded241e1e845378dd7203a01d43cb91491faa3aa40428a3b1dd6418476e8edf1c8238fc7888f25214e1c8c8048df1253244e468b8d7b214233cc4d58cbf1a0e156c6918d011f5243fc95c89df02da336c8c68e630f5a39146358ddb1c261b1c51b8edb14920ea41d59085254a448c895907f253a4a0475680a71bf219743d4915b21a53ab675687a924ba3acc7d54ead8f56320475681ff045608a47a78aeb25c6422481a8fbe9c7f49e476a87271ec61e746f687971b363b4c80e80850f4245246eb920f1eda319c3d191fb1c521eac6988d3707da0cf41f187ad0f661b54743876d1c7e1ea475a8e471b1207ac8968ce31b9a32946808cc321fe45b434d869d226a184c80b91fd0b9215343db8d691f02358c8284d698f2e35ac7848cdf1ad23faa8b6c7b30e8a45b2671d14921d536263ce87271bda1e5c6c490ea9c8f05ac0158d89014e42846f750a78f46379c79290a118c13b5693c8fa51d721c9c76a8f631bae1e848a490a6a4f347ec3ce8e290f56366c085810d0f2e49e47238fa51e6a3ae46718f1f0e4e45246a987a10d3605bc68b865d0e9639846eb8f6f203a3fe404290231cda0dd472c91b103e207a48968f310356149c7ee506b8f46428465591d9218d391e3ce810b0f2e040c8c58e4720d61eb2723caa322e244fc719879d020626ac942810d145e3f5c47f91cb211a38c47a68f5513a6391c9488a411476418482f8eeb1b56277c7218a3720c6416c76f8e41245d36ae6d587a30f3a042c3cb8d9b1a62054c6618fb30f424524934921b238e431c8cd87b31fce47e47304fb38f4634c4699816f03863ecc92c522fa45e34f292cd25921423c7a78ac9ab237e48447268a491f6934f68e588ff1b562a8c3d1927917321e740858797021a040c07e91fb1c522c5c3d58d9b1a6234cc75c8d3d23b21c8c90790c72142039c78a8f1f0f42476c0b78fcb222a407403a813921bd48be3d68dab0f4649e43ce810b0f2e47ec6988d331a6e0f8c3d98e871f760ebc1db8d5d218e428478a8f1f0d361e848ed922f0e8a39fa6d5c7a323f61eb47dd8a2f23f61e7407e810b021a040c93c87a302b2277c6d587a114de45c40a589c30f2e452478f8cab11fe472c8468b992316366c89b8c0b0eee447a71fc6551c7e1a7288fcaa322e244fc71989ab250a27448248a3b1c62447c726905d254a41fc94e8adf1eb628fc8308edd1dbe43547eb905f1dd639045f387ad1a6e34c46568c1f1e221c8c6ed8d8b14924ae471d908b210241d463991c51a060f14729513783d60e3489b9286a3e73c248f491f3211d36ae5518a2f22e244fc719879d020626ac942814b13863d6c51f8fd713a205644ef90491476418482f8eeb02161e5c8c587a323f61eb483591cb11fe4234718911f20b6393482e8dab1c8205bc0b4816d03c249e45cc810d01fa38a458b87ab1b363eec39187271bc6483c80e80750eee437e6c587ad135628bc3ce8d371a6232b46cd8c1f0dca48445248cd31f86437c94d8de0a4f345c489f8e330f3a040c4d5928502161e5c086918b23f628bc7eb8e291b3649e43d18aa31f7e0fb43fb83e71d721eb43d987230e4e1b9436a8761237e362c7ad89d1133a345c37a8a3f1366277c4e690491c8628ec51b906120c6417c82d8eeb1dbe390487c8ca303c2469c0aa906b242223fc9148a492396423429d92c5210a3ed495c8da1254a4a7471d90d515be422c84090b502de3f2c7e6901ca16b1eb469b8d31195a29bc83a8c7325c632d434a868d05f242d474690e70c0a34647844ca38f4634c469990c71946484a87cd1fb0f460fb475c87271e2a3c7c3d091a7194549e63ce810b0f2e040c086918b1c521eac6cd8fa51d721c9c79a8f1519c61e840b78e611a2e375c80e8f6f1ff2408c8da8e6d06ea1eb436a8ddb24f147ee8fd87a31e6a39648fdc79d23f643e48c48e290f5649447078f150f42070c80c8fe51ec605bc7e58f8b0f2e04346eb8ff91e72023c8da91270f5a376c6894f158f3a34c469991491d223c7c78a4e0f9a6234cc707902f1fce1e8480491871d2146263ce91fb02d61eb436a8ded0f2e475c8d38f1f23123bfa8d3c79d1a6234cc8a491db0f42070c8d350f98f5a38a43d591fb1d7243e43d1833d1a6234cc73e82c9077a3d1c37686e5207234847cf92139fce355273ec7ad23f61e7471487ab1d7243e473e92131a7642848d187a9197a311e3ce90f90f461e847b1816f0296311a73ec79d23f63ae487c87a31a6239f46f687971f321e849188f6302de3f2c0a5807523853e663ce91fb1d7243e43d18ded0f2e1ecc7cc8eff1b7e39e27ccc7b30f3a3e648fd8eb90ec643e43d187ad1cfa05ac7f08ded0f2e34c469b8e871b363f9c0ef8f5d0e02480c36a865d250e3a3c8134e7d8f5a1e7471487ab1d7243e43d191b91b661e848d18cbd0f5147ee3d6879d0e4e3e6475c83551fc247ec73e8d9b212a1e7487c87a31c521eac081922d02d632348d18d7f0f520a5474c8f43249f36246eb8dee9cfb47ec3ce87271d7243e43d18e290f5639f46d991b923461e843d491491e3e3a6273ecf990f3a1c9c75c90f90f463f8436a8d9b06aa425471487ab1a6234dc73e865d0caa1ea474c924f24264864753912d0f661e847f38e870eda3d743809026a49f1e7471487ab0caa1ea474c87271d7243e43d186d51b36) (ReplayFast.packedGroup 6 0x14643d68cb5226a1d146b08d4b0d1246626b0cf0d1ac24aca8cccfad039a1e7c934869d0f52186430987ab23323e8475d90eaa24b3eb478686490f5a1b543aa91251a8e1cb43cf87b32072073477f869aa2bb1c9474852cf9e1a302a7b9cf73259d470679a8ee92381323e58b87ab190e323c6ec8e509e3b38c47a64ce1827233827d2cf3515453eb63d18f359e6a1eb2963c7a114e246bc9634f359e6a3eb47d2879d1e3a49043d5915d020637147fc8e80a2bb3c348ae8fad1f4a1e7436a86e51b8e3cd43938ded0f2e3c7c68587251ec2475c6ed8f791c061e7c8fd8c971a96410c74690210f6637fc8f48dd72151325e78f8c971ae236047688ca523653e967d68fa51d7149460b592510e4e45f276fc7251d7133e667c8e90a0b7416c76f51bda50a4a2451f904f20c2292451d8fa3209226748de4e5b8ca21ca472d4f418f42481c7654f0d9e1a1e6c37a87ac9e1b3c347a0911d19e21e8c1f58caf214245fc3cf91fb1e1645dc06e80e70f3a37441a58def0f5645849078dcd1986370c63a87a9054e489463d8c5b0d361a5c33e903f23aa35fc1b6901f071e360c84a90dd0422085c1119101048233743da8169204547563d591d50586489a62dcf0d1e82447467887a307d637443d58caf1e1642848bf879f23f645dc3ce8def1986373463a87a918f648946e1834b241e458462d82c31afe407c6c191b503be36fc91e4f0b8f2e3c2c786517f9e1a3d0488e8cf10f4645fc65790a11e161e5c780869b0f5a1b547e74f019e1a3d0467887a31e161e5c3ce834b22fe32bc85087510f5a3c046728f0d1e82447467887a31e161e5c6808cb71e0234dc3d68caf214245fc3a88fcf0d3218847b5865122253c067a0911d19e21e8c3d68caf214245fc3a88fcf0d3218847b591bb22ee37bc68091d70a46147c7d091b30b9a122464951b5995e42848da8dbf0f413f3e7b5867b0cda45dc6f78d01194a3f3a6e8cf0d1e82447465790a11ba21a643368f0b0f2e45dc7378deea23b345c786911d0f3632bc8508f011bde3b3c3d58e6f1e161e5a767cf41195e428488e879b1e1a1ecc1f0879d069633c43d18ecf0f3e07343d691a30f5234ec62383671e0237bc6e68f6d247643ec803869b241e48946628e2f21b6335c8b14ecfa23a1e6c7868cf10f4645fc3ce834b1bda1e5c6ed87ac9f9f3e848eb4c75a142468c3d64f6d8f3a1e6c07e8f6d18ea43fa889ccaf214243ec786879d06963d0488991bb1b021a6c33a8fa123ad444e8898fa11f9d3c0688e879b1e823c343d983e10f3a0d2c67887a322fe32bc8508dd71e02398476990a502161e5c65b914d228e46746e887ab0f5a1b548d187a9244a3b3c6a4879e9d9f3c343d983e10f3a0d2c67887a3195e42848fd81cd06ce483c8dd8d811c5e3b3a6a4d0a1233a1e7408587971e3e1e8c309862119ca46ec6c0869b0e6e19d46a4875d1f7a1dcc0ef814b0a7a3e848cc915919ee33b2672cf1f233a339488986130c423e847e74f0d8f5a3d0465790a11e1a1d3c34b869b1a563d4c3d1879d0e461c943a6872724b63ddc31087ab0f521bd43cd917f25823c4474c8f471e3e354c372871d1bb6475c6fd90a31ef246cc7828e750f4248f488d4f79a3ae10a42948d4d0a694b068508f7b1b92127404f92c0995f1eb43ce8caf1ef21e8c8bf86f50f353de63d68f790dea1e6a7bcc7ad0dea1e747bc8eb90e4e3ec46f687969f631e7465787a31ef23ae43918fb120da3a9c6328d2ea0db1e7465787a30f5a3de475c874f0e4a1c8c7a08fb107ca1ecc83686971ed63c7c8c186210f5a475c70191b30a52146c910506d8f3a32bc3d187ad07ca1ecc8368f411b0e41141c08fb11ef23ae466c8aeb0f521c9c3918c1f13be2f9c4d58a2f15462e64655906b11fe379c0b4816d1e5a475c3d58b1723a21b946f58c7b0f3e292491e8cbf1c0a3bcc8df91cb25ca05bc8798e390102372c95e908d1b4629bc6218a3f1e2a4ae485692a5209e4a7471d8dad1dba2b7c84590411dbe42046d890d520ea49da66cc7ad0c3a10c48104f799ef21e747d88caf0f460fac75391d724721eb27bccf0b0f2d4ace9598e8c9e833d043d180e91ef23d043d18cd90f360fa4753917f0f5a1b5491c91d70f2e3c2e3ce834b1bd93de666c879b1ea63ae43d1874d0e4645fc8d28f7918ca1e5c697d0a323ad3ef63d190c51a763f9c7de4f53995e1e7266cc6f50f593c7678e8cd89d3f1bd43d64f7f87da3dfc0b58e9e9d8f330c7634ef7a3963bdc3cf4ec79d8e14247a94f4f8dea1eb28d0c7ab23423fe47a74d339a6634bc69a87b30ec6483273ac7b31b023a1c73a4c718f3a375c8e083550206382c7bf816b189e0f8c63881cd1fce3c2c90486d50f5948263d0879f1bae4824783875324ca44a432890070f5200ac7a18fe3026e149c87890ef1b363a4a7f1c79f1fc61e841908d17219a36748874e5f86961c9c3ab4ff18e4e0d2c3ad4e2f872638bc7f88e5ea3f747ec76a879aa4d3195430e869c9a63366c698806f239e49a276ac6f50f5947ee8fd8ed50f4636ec93c83ed07c61ecc655865b1cf149e66dd92791a6234cc75c87271ec63d443d08cab1d2136ee76a87a323f636ec7dd87ac9b7728bc8b8913f1c66472c47f908d1c6236ec7a689d3252228fc76a8aa30f4649e48fd8fd70f3a38a43d58d371a6232b46cd87271ec6))) (q (q (ReplayFast.packedGroup 6 0xb0c86b4c69989e1ecc92f91fb22ee37bc6528d010f5a1b546348e8d22f21bb48f94f2da4be1eb48d187a91d323cb43d54db39b6640643cf4db38f66497c8628fe71b661eb436a872f199a1c9c3b98ded227a3a547e78796a033497c93890c51fce36cc3d691fb20321e84699900b217a1eac92d8e6f0cba47743cb50bda01643147f390190f4234cc74c91fb213640643d090c51fce36cc3d686d5212236fc85e915d19f23b9c8c581032126104491c853a9bb33a046e28aff1bb2368c8f88eb51c5a35fa805d25f1b661eb48d187a8a3bb01bc8ee8023033202a267cc7a1241a34d467c5271992e196c76f8eb90e4e32aa92fc7b31b5e1eb436a8d4b24be1c9c938900b00ea430c8e09223214a3ba417a90b3208e379c05290c71a2e1bcc74781550f5638f480690aaa14b497c393900b00ea39848528d971a961ecc3d686d51b5e43047f38e8d0ee2358c3808dd31e81497e6a587b30f5a1b546d78eb924be33347748f7f1a421e7c7f392191d1a1e8438087050dda48e48488c531f36345429d91d31d4247a43cb903722423cca6b2c7970f66396c6b28f9d241a481c7f58d0119be33fc649908ea0171eb437987ab20163efc7748b170e4a3bdc39187271bda1e5c6a587b30f5a1b546d78a2f1fae1b9437a8771197e277c8ec8d1f218e26ac8238dc71a1638e447f8e8d1bb6438c9448c4b25761c2c3828d6b0f3e29246ca912f147e26748de8e43241e36f44d9905f146e4ae44e99085210e412494e8a3b209a416c9588e4121aa4a047788b0f1b0a1e8453792a3236e3694647922923ea34626c2c7251dee312c8de8a491c7226744d989d3209228ec826905b2576390c51b9085256243546de92b9210e4a749408b0f251228fc7eb905f1c823bc43cf91af1c0205bc6c2810d1b4a3f0c72851d9a3b243d48359046a0171c9439187b324e21eb46d790c120163f9c3b886e50f42481c7cd52718e4e37b43cb87ad0daa36bc15082f70f523cd4860843124e23eb2823c7b30f5a1b548238eb9234a1e5c21787271ef61c8c7ef90c7202a1b949088f2b0a6e1e7c7008d4d1aea1e847e8849922b93f7e7f3842f1d721b54372877124723f7c8a74e4b9732392c5ce90731b6231248348fb91fb2361c83d8b9a9d1735947f54e6f9cde426c6f752719ad648e429d5083a27e3e8c4ce89b3139a390c51b9085210649c45234d199a3214ea70ec79f02de387283ed07f20fa29c48798e8aa1c71eb487191f6a27b040c89e8ed3249e1e5a835c79b0206345c701906b2399372683f929ca35b1e846da8571235932ae6558f7b1b9212746f690289f134a147c49260a4bf1b5492f4c978f5a1b543bb925e9c071e6c6278103245a4732966c10b2599497e32d91c8a08f19343968fd09e931e7c5238fa325723d227d6c7ad0c3a3a32666c6d5243d3cd679a8ccc9eff3dfc7d64ddf9bbe3eb281cd0391f593a9e79a8ea69f7f3efc7d65239a4723eb2638cc711f59486679a9218a0d73cd48354fa59f4a411a781cf351e0542f679a90bca46348c47d650c59e6a43128eccf3523b23eb26eecddd1f593e5e7cb8fac9a4334847d64d859f4a36128e3cfad1e6a471a68fcf351a3d41be7d2906e9abb35747d64de79bce3eb2967d2cf24bd40c67d290309a773cd469d4c9d9e6a32727ddcfbb1f593c4679a8f109eb33cd47ac4f499f4a3d2290ad2151f594a767d2929ca38b4b3c8e24d4b9a963eb2630cf3518c148b679a922ca46748cc7d64efd9e6a3bf26d9cdb31f59387670e8fac9fcf3f9c7d64f799e6a3c42848d0911f59414e96790529c4b3e9471250759f4a41d280ad0151f5940468088faca0333cd480c4eff9dfe3eb2770cee11f593d860e48fac9a1705b47d64dc782d23eb2740c0e71f59371606e8faca2fb07ac7d6525187ce3eb26d7c0e91f593d2e0e18faca1eb07847d64f8d839a3eb2863cf35218d46e679a90c49f1f0f8c7d64c4f82d63eb2860cf3521813ba61f68fac9b9f1cdc7e85167a2ce1eca8b8c79d1e6a3eb48b88dcf0f363ba4850816b189e1ecc3938f8f0ca219248dc879f243e1b543d651b99f5a040c0b581c323723e3487a83ad1bae1e5c8f08f4aa2e33eb479a8dcf0f3645c40b58c4f0f6646a67d68f350f3e1cbc0b591a9243e36bc9288d5d218e42848be51a98daa1eb28b8cdcf1f161e6a87bc72f1fa13e3e3d686d52391373e37a87aca2cf459c6e74f699ed21e726d7c65b1fa13c367868dae9c673c343ac4fd19e1a1d52775cf0d0eb547267868752a3c347ec8f04ec79d8e1e6a6f6cded0f39324e89a8c929cb7453472d4d919b2247226d7c3f307e141a696790691b5d31269678c48a0bf3e9482f8eea9d533e947548eea9b5f4b3c6d78fd09897312c719513fa27e38ca82dcfa520b54b6e7d292daa5633e9495852a79f4a4a9a861c7271da53ac67588698a0173cd47d68ea720163eb479a90c31d4e1e7490c879f03921eb40b586d51fce3c3439187551f1e14dc739849321ed46de7d290751b0a42048db908b22e246a28cccf091ce940de6f6879ca43f3c3490f51cf9f5a428484c91cf206d4b5e08992d69ac304040b88e0aa5c33c3497052b39e1a4aca815cf351f5a3c343938ded0f2e3bfc91681cd0f3e40ac8eb85191ac21d5434792b3a5c24aca6b0cf351f5a428477e922d1dfe07343cf87a10e4e37b43cb902b23ae) (ReplayFast.packedGroup 6 0x37b43d58355104e3f1c34c8e1b22213fc637a87aca22f445c7f84cd199a23d343cf4c9d993a3a7c3cd4c9da1ee32743cb909924be39546f64c9d8f5a426487b8e87193a1e847c790390f3e36bc92f8d4b23923f447468d630e6a35dc7638f35242142667438c9d0f4236bc34990991b7e1e5a87bd0f71d721c8c3a58f3d21321e5c77e87a1200e36fc8e3879b239e1bac8fd87691a621e7c8828e691d0643828e3d0f71e7a42643cb8efd0f4236fc34790071d721d2c3a287230cb6197474391c71ef2313c7a38e731d1a4acc80792009dfb43dc79e90990f2e3ae43a587230cb619747438efd1e224b548e383bf0f36313c3d686e51bb638747394f3da1ee19443248f3d227e3ae439187270caa2bac3d4865b11fe28bc7eb8c1f1d0e42846d78b991ed21e5c6df87a114e23c4496a839b0f36277c68b8f59235e3fb48be83c507820f0c3d68be71b9641ac8e68fb917ba2e2437286f3147e26ac0869053197e3aa48de8dad253e4b6c81892a71c82420c6e48cb89ed33ae439390370f361bd43d650f78f5a3ae487b87251ed246948508daf1f2e468c92d8d470f521eac7f98f1f1d321bd43cd51a59d0e46943cf8f8d1f462e649288ea6a34b43dc75c873518a6357c8d286f50f3546963918e87234a471c3cb8c4f24213e8e75c8fa30e4a1c9c7438f8d225e1e5c75392510dea1e6c63091c719b2371c6858aeb195644bc3cb8fa31d7243dc8eb89ab1ed21bd43cd89df1d0e2f9c8e58e770e4643cc89f8a2f183e23fc8468e311e3a3e244e992891ef228fc1e283c107861b943798fb917ba2e2465f92110f562c5c82992b9149237ac6d68ee11f4a02040418da2a25f3ae439390370dea1e6a87bcfd11f471b543d64f699ed21c9475c4f69945e3f5c74387a114e2307c75c872725aa1e6c4ef91af1b9628fc7548c9d234a2e643d68be70daa3d647b4879f148e3e8c87b904f19563f447dc92db1e221cd439b90531c820f041e18c531e7a2f745c4912f227e36b47c98e07133a33444e89001258e28ec94e904d254e435456f8c731e9226ac627906a9ed31e8496a879b1d0e3d843d68eb9234a1e5c3938fed1ed23d8c7c5816f1f9604349698ddb00ea3a1c7b08d1319a602541ce8f109eb31e847438f610f5a3ae48d287970e4e3d647818eff1e3e376c3cf8f6302de3f2c0a5807524294b5637a87ac9d0f3a1c96a525f8daa1eb2743ce870f5a497c6d992711e8e3eec7bc4e878f661eb4743879f199a1cbc39390370f2e46ec3368f810e02441c8d48c4f0dea41aa8ddd25f0f5a1b54743879f0f661cbc7e8864924e2333439390370f2e426c8dd91670b9a36cc6ae919d1f021c043858d91214231848834d918f3e364478f8def19fa34146528f1aa33b1944324879f0e5e19e43428687233a364478f8ca51f423a228b3c6510c921ecc3cf872f22ce3dcc74a4e87a4be49c46d987ad1d0e3d1c7bc8fbb8ee63eea743cdb30f5a3a1c3928fba9d0f1eb4376925f23f61eb47438de314de1e847a789df0f66497c93888ff2396312c879908d1c623e2494490671e3a274c7ea8a411d52467c5178a3b20c24b6c7208727206e1e5c6d987ad1b0e2e646da903d228e39d460f8f790de646b43d591391492345c3728ddf197e26ac78691c520de388470a4e758eee467e3d68fbb1b6539861aa80751cc1378e3d686ed1bc53dce3438f1e9c1701bc0858e0a9de343547788adf1ee6467a743c7b323763a1c73a871d0d39378e0b791fb1b661eb43d98fbb234a378c03a8ef91c0244bc81e91989c031eb437a89df1b663eec517925f24e223fc8e58c4b1c02040c4d591bd235e1b9465f929f20b6423472692b121aa46943cb8777183e41f494e8adf242246bc4ef8dcb147e3f5c3d9925f24e223fc8e58c4b237a417c94f905b1c82361c5cc8a491c4a31cc8e24db38f5a1ecc92f927111fe361c5cc8db3183e3b7c75c8f790e461c9c51791a51e8e3f5c3cb86f50de6345c37289df1c061eac58b8cbf135638e49448a3f1e5a47ec8e5916118964aec4ce91bd1c8626cc82f8a3713a6412451d8c6b20b639046ed8a49210a4ac47da929d25023d2c8dc90c11dfe342c6e291a322ee47143d48aeb259e44948ae8ff9206a04343d08ce121fd3d2e8fd8fe71e96483469a8d549e5b36cc68b8eb90e4e1eb437a8e030dca46943cb872324221e7a6d9c7ad0daa1ecc6d98c4f1e5a1e7c3978ccd1fa21c9c3b98ded0f2e475c28c92b30d0a3df49708f089e5b36cc3d686d50f66497c8fd8f2d21423bfc9189233226a32d43d08d332122479c3cb909b219645e474686890eea3d728bcc7a923f61ecc92f87ad2142479c3cb909b196a44d462786d522f2463c8dd908f1a020fec6b390d123da3aec30390e8a11f1e5c8bc908f23e647a41fb8e8a9d771eac3d687b322f2313c36a91f31d7643aa8c7c7b324be1eb436a918f0eee3baa865c7970f42313c3d686d50f66497c32a90cb1f5a10c4934877f22f2359429d8d111e11479e36a927100de042c84c8e0b2186066477591e70f52463c7d650919e5a48c43d092331a663fcc77f872524be1ecc3d686d5200e3bac8489203231e48d2796cf2d0f66497c8fd917718d21a6c324865120223a443d05011a4be19243288f2d0f5a468c3d48f4b1e3e40448f04c699b663cb463487770d0a1eb436a91c8989b3d2c0b78c4d1e62)) (q (ReplayFast.packedGroup 5 0x3b9a64ecff10f363a1c87b8f8f2496313c8b887a1245a32743d6925b200e44f43938c712176345c704524b9d0e492c7c6879f239219543d48ff10f3649043d58e991bb61eb28e4c7ad0daa47243928e8724963e343cf87ad0daa3f4439b8f610f423fcc7f8879b21ee395481b87971f1e47247f387731e3e3b2c8158dd720a9492e92587a1242247ec74390f71f1e1eb464e8eff0daa35c464292d7192e373c8eb909b0a32161c2c285831bde3f449598d01194a401c3428d8c992f3a1c87b8f8f193a325c77f90c5242247ec92587a1190a4b5c7ab8b1714de3fc44ef89ab11fe472c6259285251243cc8468e3119a2274c8248a411492413c96d8a2f1476413495390d50f3643043d68e5d1b8e39bc7408f551c8628dc842907f253a4a045878ee5207e1eac8338ea91c82468c57587a917ce2e6438e8bdf1b7e19448a68e5b0d36445c6c591bf21623c8477892b91c7636b4845908120ea36945858eed20f22e7c8d08d7f19020dc48a08e231bb24aa46db8e4aa34319443d58ff10f3643dc7438f8f1cba3bfc16187772342424a6dfd21124961e847378e8721ee3e3c64e8eff23f6321496b8f570f561eb48d187a91cba36fc34d91171b32322c1c982c324da3fd472f8d4723c136669088e8721ee3e3c77f924b0f4247ec64292d71b7e445c6cc8d7ea22f1eb436a90f7222e483a6ccd0f71d0e3e3c77f921123f6492c3d08c8525ae366484d8e909d0340fc3d587ad193a468c3d490f71d0237147f8879b1d0e3e3c1a9810d25b207fc90790b9013602747618def1b9a475487f91011afe31446418f949cdf3a1c87b8f8f193a3bfc8fd8c8525ae36fc34b4f57993a1eb44138f571cdd4b5e3d68c9d1d0e43dc7c78eff23461ea47f8879b0daa1e5c74c806f25ae35843d5882724b63f1c3778eb10d32194470d8d9321b532163d68c9d23461ea47f8879b21ee32146438355244a1eac4138f571cde4b343cb524ba42243dc0b7924b1cc23fc43cd90f702de382c3cb8e87072a3e3c77f8f1f188e3cbc05d8ebd1ad9311e74390f71f1e327477f8ff10f3605bc70587971e3e311c1ca90c51b8e1eb472e90c11d021b548038f1324b61a5c77581c10f5639dc0a68c4c988f3fc43cd90f702de382c3cb8e87072a3e3c8628eff0e4e311c7b18f1f02963e42925cff10f3643dc908816f1c161e5c74383950f5a3e3c77f86d51b9e475c2c3924b1fa148463d692111aae35646294dcf8f5a1b543248dcea4231e7c9088d5f1ab6314c3d652119d0e43dc7c78c970f5a327477f8ff10f361b549088e830f2e38640378e0b18ba430c8e4921f1c66197432a8e7701521ea462f8e9925ae) (ReplayFast.packedGroup 1 0x3ce8ff1193a1eaa7f8cff10f363a1c87b8f8f2496313c69d879f1b9e45c43d0922d067a37746ef87971b9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200200210000000111102000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200200210000000111102000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200200210000000111102000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 176, 180, 184, 188, 220, 225, 237, 249, 253, 256] 0x12200200210000000111102000000000000010000000000001100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
