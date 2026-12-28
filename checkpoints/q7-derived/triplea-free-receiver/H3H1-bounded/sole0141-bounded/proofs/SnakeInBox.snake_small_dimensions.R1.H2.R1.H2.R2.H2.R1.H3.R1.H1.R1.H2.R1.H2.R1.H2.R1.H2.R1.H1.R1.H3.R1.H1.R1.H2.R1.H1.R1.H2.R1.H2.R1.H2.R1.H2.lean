import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1de39c718c7)) (.fork (leaf 0x115189) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c230450891) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10117b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a624c29813)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x73)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d232462849)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1c23746c861)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29446885)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1be1842f81f) (leaf 0x11b886))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1c234464851)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19a31442845)) (.fork (leaf 0xf61b435863) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1121dd)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762dc59833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431845) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x11221404805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d638c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158880)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a24446885) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21c434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1942682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234450861)) (.fork (leaf 0x12621441803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1822e450899)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842f859) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x5a034)) (.fork (leaf 0x16e29c43827) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0xee1bc33863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc74871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1622b44682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1da374668c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1c2374688cd)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23045c899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c468871)) (.fork (leaf 0x1b22644a819) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c698cb)) (.fork (leaf 0x10a17b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13225c0c817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x106a0b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x7f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b879)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237450861)) (.fork (leaf 0x12622c42883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10915f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x340580a012223044010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x128820))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4708c1)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x19e32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3846f89f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214424811) (leaf 0xe21a428849)) (.fork (leaf 0x1161b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464899)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1762cc5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23c474869)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca32462885)) (.fork (leaf 0x1d21c434829) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f21e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109145) (leaf 0x10a20c02803)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d474879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1d639471863)) (.fork (leaf 0x14a25444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023c4608b1)) (.fork (leaf 0x17e2dc59897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc216428821) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x43)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d2324638c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x202304588a1)) (.fork (leaf 0xce18c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1422644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x15e23c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc36869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x119802)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23045c8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e21c436851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b22844c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x104a07) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1322540c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822fc5b83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b45686d)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x7c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d232444849)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237468861)) (.fork (leaf 0x14621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10115f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e238468851)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ca2d452885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1762744d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19231c24847)) (.fork (leaf 0x1111b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc58841)) (.fork (leaf 0xea19431845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x114a27)) (.fork (leaf 0x16e2644b887) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x5a09406805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23645c879)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32462845)) (.fork (leaf 0xe21a424829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c61ac31823) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1aa2744a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1161ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1da1f43684d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12a23442883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x202384608a1)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842f851) (leaf 0x11c888))) (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x5d03a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ea2d459895) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822e450841)) (.fork (leaf 0xee19c31847) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc58871)) (.fork (leaf 0x16e25c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c23045089d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2023fc788ef)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a884))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14226444819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x14226410819)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x16a2644a885) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc3a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762ac5182b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c236450861)) (.fork (leaf 0x11621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2c851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a626c4a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b867) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4e01c)) (.fork (leaf 0x16e29c51827) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ae32463887)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17626c4581b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe21b42884d)) (.fork (leaf 0x1722d459895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c23045089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1da394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe1842f81f) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1141f5)) (.fork (leaf 0x13a26c4981b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459833) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x5209404805)) (.fork (leaf 0x1622b45582d) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411822042804) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x64048)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d2364648c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19231444885)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x20230458841)) (.fork (leaf 0xf21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c476871)) (.fork (leaf 0x13225c4a819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3205c0a813)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc34851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1c230450899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718a7)) (.fork (leaf 0x19222442809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb0559232)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822e45a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436869) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c474871)) (.fork (leaf 0x1422644a889) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x102a03) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x420740c815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a25449885) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf3)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1c43684d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a26c4681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2374688a1)) (.fork (leaf 0x12621c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea15429845) (leaf 0x19a31446885)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7567236))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e23c4580f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1e234464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4788e1)) (.fork (leaf 0x15a29442825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ca35462885)) (.fork (leaf 0xda1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213424845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12b826))) (.fork (.fork (leaf 0x104147) (leaf 0x3a05406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023e46c879)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ee2dc59897) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32462885)) (.fork (leaf 0x1d21e438869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1c228430821)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16a2744a885) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc34859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca15422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x20238450861)) (.fork (leaf 0x12a22442883) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1f23645c899)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0x11c808))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ce32463847)) (.fork (leaf 0xe21b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11519b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xde19c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23846c859)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x10716f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14e25c47887) (leaf 0x132834))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023e4788e9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe1842f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c458871)) (.fork (leaf 0x1b22844c889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc216410819)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x108177) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d62b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1c43682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1422744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1c236468861)) (.fork (leaf 0x14622c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625c4a893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c49853)) (.fork (leaf 0x10a175) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x42004)) (.fork (leaf 0x16e29c51887) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17626c4981b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x19a32c2684b)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ae2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da394718c5)) (.fork (leaf 0x11e22443883) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1842f84f) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a464869)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231442845)) (.fork (leaf 0xf21a424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1111f5)) (.fork (leaf 0x1762744d893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746689d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x3205404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46c879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c21842c851) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a62cc4d893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422744d81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf21d434865)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822c450841)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc36851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844c891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19226444885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf216424819) (leaf 0x119882)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a458871)) (.fork (leaf 0x1422644a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6989b)) (.fork (leaf 0x10817b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449885) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x105177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x7e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422744a88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023846e861)) (.fork (leaf 0x10e21441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x10615f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ae35469853)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023e4708c1)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xc216428849)) (.fork (leaf 0x1141b3) (leaf 0x173ee05be)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xea19431825) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1da2b45582d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1c437867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d2394718a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x105603404))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be1842f857) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a27446885) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2d459833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1121bf)) (.fork (leaf 0xda1a432863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a25442815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d434859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1201c02803)) (.fork (leaf 0x1622b4558a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x19e3346584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1ce39471863)) (.fork (leaf 0x14a25442883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4588ad)) (.fork (leaf 0x17e2dc598a7) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x10312b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x60040)) (.fork (leaf 0x1111a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b2324638c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6e861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045c841)) (.fork (leaf 0xee19c31827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f236464859)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10a16f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19226444887) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1842f85b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434849) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22844c819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588ad) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1aa2644a885) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d62ec5582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x20238468861)) (.fork (leaf 0x14624c42883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ae32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c236464899)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd212414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1c43784f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be1fc3085f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1101e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234464891)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462885)) (.fork (leaf 0xde1b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x9211404805)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e474879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411821441004) (leaf 0x131832))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610b816028020) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225449885) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x129822))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x6604c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c50861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x20230450841)) (.fork (leaf 0xe21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b468871)) (.fork (leaf 0x1b22844c897) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c437851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x1f23045c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31dc11dcc870477325c11dccad0477331c11dcca7047732a411dcc9f0477325411dcc85047731d411dcc630477317435e40a9802602a611980a983ce02a611b80a9847202a60f880a9846a02a601380a9815208ee113823b995608ee61d823b998a08ee628823b99be08ee632823b998208ee63b823b994e08ee6438c968027004c11dc2351931004e009823b83e23222009c2390027004c63c4239846e08e611c8c68846f08dc11dc1e718a508de1198237846e3102119c1e3046708cc61341e3983e078e0f18c20844f089c6664011802208ee11a823b83e208ee009823b847208ee0f3823b846e08ee670823b99c608ee666823b804e08ee662823b815208ee655823b993208ee644823b98f208ee634823b98a608ee61f82279866089e5b68c3481533334054cc9d01532e1464f4027999a009e6598027971232d2008c027002308e4008c013002308d4008c1f10023079c008c23300233324008cccb002332cc008ccb5002302a4008cc53002331a4008cc7900233224008cc99002332ac008ccad00233274008cc970023321c008cc7700233194008cc5100230044113cc27044f30ec113c1071865004660f801180223082054c237015308cc054cc3f01533104054cc350153309c054c0a91841009e1138027846a009e0f880278026009e11c802783ce009e11b80278466009e1128027995e009e6588027993a009e64c80279912009e63c802798ce009e634802798b6009e6298027987e009e62080279866009e6148027804e08ee6058c108473079c11cc23b18a9079e62481e783ce312a113c235044f089c64d4235991a08d60018c8e844f07c4113c227191507c663e81f183e231fa113c013044f089c63d40138486004e11d801398d6004e636801398b6004e62a80139892004e0098c4a844f089c11ac24318dd089e11a8227844e316211ac239046b08d46234239847e08e611c8c30847f091411fc23f183909167f982459fe23022121c227048708ec62b4227846a089e1138c44846b08e411ac235185d08e611f82398472306a11fcff1047f3fbc603423b844e08ee11b8c42844f08d4113c227185908d611c8235846a306211ccfef04733fb46024237844e08de1198c2a844f08d4113c227182d08d67f682359fd6300a119c2270467089460a42279fd6089e7f48c00844b3fa4112cfe717fd08861108fac84473eac110cb411f51002e0058e94843f002c749421780163a4210ac00b1d1d084e746800b96723a22004c00900172ee40054211801208465db800a800f0024003cbb50015001600280079766001a107c005041f2ec4003420d800a08365d7800684170024105cb950015000e00280039702001a000c00100072dec00141f5800207d65bc800283e700040f9cb77000507c600081f196ea000a0f3c00103cf2dc400141e38002078e5b4800283b32d0c0eccb3b16a9075e5a081d796722d4a0e9cb3b03a72d0c5a841d1967207465a08b4e839f28cc00541cd9462002a0dcca2f001506de516800a835f28ac00541ad9452002a0d5ca27001506a6512800a834f281c00541a59406002a0d1ca01001506864ff800a833f27e4005419d93e2002a0cdc9ef0015063e4f4800a831b27940054189801606264f08008830f002c0c3c9df001105fe005817f93ba00220bdc00b02f727640044179801605e64eb800882ef263400341759316001a0b9c987000d05c64c2800682df260c003416d9302001a0b5c97d000d059e4bd800682cb254c003416392a2001a0b0c94f000d057e4a6800682bb252c003415b9292001a0abc945000d055649f800682a324f4003414f9272001a0a5c935000d051649980068283001c0a0c92f000904e600381399256001209bc007026f249c00241359216000a099c9090005048e4838002823b1e1c001410d8e26002a084c711001503f6387800a81f71c2c00540f18e0a002a077c6e5000503ae371800281bf18f400340d78c76001a069c639000d032e31b8006819318cc00340c78c62001a062c62f000d030e3168006818318ac00340bf8c4e000a05ec003017b188c00040bb8c1a000a05cc60b000502de3048002816b181c00140b38c0a000a058c603000502be2f98002815b17c400140ab8bde000a054c5ed0005029e2f58002814b12a400440a3894a0022050c4a30011027e2508008813b127c004409b88ee002204cc475001102562398008812711c4004409188de0022047c4630011023622f800881171174004408988ae0022042c009010b115400540838012020e228800a81030024040c44f001501fe004807f889a002a03dc00900f7112c00540798802001203bc3ff000901d61ec800480e70f54002407187a60012037c3d1000901961e7800480c30f34002405f8792001202ec3c30009016e002805b8776001a02bc00500af0ee40034055800a01561db800680a70014029c3b5000d01461c88000809f0e34000404d87120002025c2610001012612e8000808f06b4004404583520022021c1a7001100fe0d280088077068c004403583420022019c19f001100c60ce8008805f066c004402d82ea0002015c173000100a60b68000804703240024021818a001200fc0c10009007605c8004803302dc0004017816a000200ac07b0001004e03a800080230144000400f809e0002006c0450001) (ReplayFast.packedGroup 6 0xffe20f8f5287eb3e5c1fac4ed1f310fc614a8b3082ab1b5c0aac6db02ab05541f8c0c303a50efe5a283bf95d20efe55183bf96920efe5a383bf8ad60efa1f6cb470989065e34e819787a2065e1ca8197841e0742096c197025b1bbc09643e98d4e0fa64ca86da87cf13841f3c4d903ad0efe5a383bf968a0efe57383bf877e16521f1c82f16690f7632283dd8cb2074a166c2cd16650f6e10683db8a2e0f1a1eccb2f07b31de41ecc78307b306ac1c743d796620f5e28c829487ab124410143a396920e8e2db83a387460f5627081d687a72d1c26143d18d4a0f460a68b34879f2cdc1e7c6ef11010f365a384c687970e7c22143c9966e0f2637a83c9964e22021e2cb2f078b1de41e2c783078b06ac1e2ca4703b10f0e41b888887830fcc59e43bf8a4a2d1a1dec3eb077b0f840e843bb8ada2d1a1dccb3707732c6c1dcc8431111017e5a4805f80be0ee603085ba876f2d141dbcaeb076f2a541dac595168d0ece3be8b2e87633cfc1d8c0051e810ea61848336874b2cdc1d2c19306590e8e2db83a3814616ea1d0c26b16690e765768b44872f0cf41cbc2910f910e564ca8395933a074a1c9c1b507270774104411d96920476588811d961e047608e8393826a2d321c8cb0f16910e3e39e81d8871b1e443e8438b92e20e1a1c4caeb07132fdc573438792ea0e1e4bc8387967a0e1e1d3843e870b1e443e84383810e0e0e03e8b4a82e32d240b8cb0b02e305c4588438183fe0e061008381805e0df21bfc64b06ff1f241bfc06b06ff07fc1bfc20106ff06cc1bec09503ad0dee30b88f686f3259c1bcc95b03a50dde24d837580d607fa1b9cbad0a15030606081d286e32ccc1b8c7f306e31fb41b8c79506e3057c0e9436f9346074a1b6cb3306db1e4c1b6c72d0fe50dae072836b867a0dae14787c886cb19b43f8436385f60d8e18b825e86c31cfc1b0c74903b10d7e59b835f83260cb21aec5e516550d6e556835b954a0d6e599835b8a862d221abc56d0b290d564888b3e869f036c14a434d8c3e2cfa1a5c71d06971c540ec434780c60d1e0708124868714645a343418ade0d0657c8b48867b070419ec71f165d0cee4b9833b92e20cee4b6833b824a0cee0358b3c867316f45a443298422075a193c29b16610c962dd8b48864719343e4431f91022cda18eca95063b149459843139fca3fd20fac1f51e150c1e0fa8f08860b07d478342ff83ea3c12054c0a91b9d0bf60548dcc85ef02a46e542eb81523722174c0a91b8d0b9e0548dc4802300446b04105820a352a172c1051a910b8e0828d4685bf04146a242dd820a350a11dc23b1a490b6e11d8d2285b308ec69042d78476347a169c23b1a39004e0098d1285a3004c6884239847233d2161c23919e508de11b8cbe858308dc65e424d849a328a15fc24d194108d611a8c92857708d464841f183e2320a15cc1f1190108ce1198c728487090c63042b58486317a0f3c1e7189d0ac60f38c4c83c7078c61242af83c6308a112c22518250ab61128c10854b3f9c5fe429f96862a5a14bcb430f450a1e5a0857e85072d04294426996720d5a133c15104cf26440e94265853e2cc2131cb0704c71384131c53f0b79098627d82618b5a111a12fc889166d01060208b2a84bb1e4412ec79d04b70b2c599425795462ba212acb3d04ab0cf412ac39b06cd094e59e8253922e094e4928253967e094e19e836684a3137c128c4e703ad093e598824f81b60a6a0facf0103eb000478140a99b8202a60fa8dc2802708e4009ccf90027004c0544245820209160818245966609160e882458cee091610681d2847308dc11cc2390489004e11c80138026331a11bc24d046f08dc6524239846e08e611c8ca8849b3274126cc9f01cb195c072c0e516550916661824599b2091666d8245804e32f211bc237048b08d464a4237846e09160f88c84846f08cc11bc23718e908ce12182338466318a121cc5b0487317404bc619012f188404bcb2b012f025c5974011820a00460088d4c820b34fc082c20b1a81004600881058026041611c81059a760416694810584920416121810599ba04166628105998e04166598105994e04160828c9c848708ec121c011048708cc121c237048707c4121c239048708d4121cd3b04870924121cd3d04873494121c24704873444121ccf70487090c122cc63048b31d4122c245049b3214126cc951951092669582499a5209265c68ccc848f34ac123cd29048f33fc5c842458466091611b824583e2091611a82459a56091667b824599f20916673824599b20916661824584860916631824598ea09166428245992a09166528245993e1ad2121cce7048734ac121cc5d0d6d004611d80118022349a11dcd19047707cc68d4011802208ee11c823b802608ee68a823b9a2e08ee67f823b8476090e6538243998e090e054824399ee08fe672823f971e339a054c0a919b908ee67f823b993a08ee5c38c9e802708e4009c013195908e611c823b846a325a11cc239047707c46434239846e08e611c8c76802308cc0084237846608de11b8c64846708cc11dc1e718a108ce119823b83c608ee112823b987608ee61e823b986608ee61a823b984a08ee608823b981608ee5b08c0c8023004411dc237047708e411dc013047708d411dc1f1047733f411dc0a90477337411dccfb0477339c11dcc650477)) (q (ReplayFast.packedGroup 6 0x162e279858b836e162e198858b8dde162e031858b8aa2162e2ca858b880e162e2b6858b88ea162e2738b3286bf20141af458786b6161e55585879542161e59985879692161e2b68587862a161e27d8338866306dc198c1cd0663161459b4199966e06660cc83308b0b147419845838fe22cca2c0cb3f0b03224c2c0c61b11f9154e59f85539202154e36688fc87b72cd41edc8370aa5077e1cf81df967e077e5a381df83be0f6e30f834283bf2d1c0efc1df06872cbc26241df87ee077e27981df8aa2077e0e781df8356077e1cf81df875e077e27a81df888a077e1d381df967a077e2bf81df9656077e0ef8343890e0d0e0398343967e0d0e47e8343912a0d0e3648343839a0d0e1d28343968e0d0e0db83438e8a0d0e59a83438b020d0e1a183db81c20f6e2ca83db880e0f6e1ed85838a02160e2b6858383a2160e2ae858381e6160e23a8b328b0315442c0c4450b03121c2c0c0730b032cc42c0c4910b03018c2c0c1ff0b0312a42c0c71f0b0306f42c0c4070b031de42c0c86d08d115fe59f857f8c2e15fe44988fc83bf15440efc6ef03bd15f600281d284ff1e5c13fc27f166515e67db85798a663ee22bbc6b70aef1ae427a45718fa62cc22b7cfdb1fb9159629885628abf22b42afc8a508b9154e3c883e28aa306642a8c6f7166d15367db854d86b63ee22a5cfaf0a970c747d844df8f22137a2a4cb450a930fdc2af42f585ea2cd2293c0db0a4d077e1968b3683b7077c0edc1db1695151e59a8547862a151e13f82f48a8b1b442a2c6cf09e9150e26d820683c307842a1c1ef03ad14fe59784c48a77133c0eb4535966214d614a853584ca14d6291853584de074228dcb2f0989125e28d8b488927124c24bc4970a6b2d1429aca1b167914be59f852f91f614be5f688f88a530fcc293c06b024914962ee8b2a8a3b0c0428ec2fb0a3b0c0c28ecb490a3b2ccc28dcaa30a21144e0f382428a232c445a4450f9d2e143e4508e988a1b224c595450984d60992281cb47098913fe33084ff8cce074a279cb4709e706ac279c1cf09e713cc27fc9c909ff274427fc4f5098513ce27984ff965e131227bcb3109ef222427bc80b0fa513ce3b284f38dea13ce59b84f3972613ce4df84f393a613ce0db84f3839a13ce59784f38e8a13ce59a84f389e613de1988b3689eb23ec59f44f3860213ce18184cd961a2d22190c321099913c641e84f1908613c659a84f184d62cca1a6c4c5069b130c1a6c4c7069b0d343bc44ef881613be20981d089db2ccc276c7f309db2f3c3f5429d853a2cc2273c4a909cf03fc09344e5827613960a181d089c72d14271c97109c70d6c57644df9666137e41b84df8ff21fca26ecb3509bb0bc426ec02305e9136e0f484db83ba075a26bc77d09af1de426bc1b7069512a624384a9824a12a65be84a889ab2d1426ac7f909ab12ac26acb3309ab14c42af44d39662134e135829c89a32354268c8df16990c8618b8321907e2cd2187c30f06430c84268cb37099b2114599432f966e0cbe184832e89972294265c8ad08c913264ae84c992d2074a260cb370983062c19644bb829212ee1e881d0896b212c25ac843096b2ccc25ac1dd096b09ec16644af907a221a256cb2b095b179c256cbbd0bbd127624e84ad956a2cca165cb33059709fc16544ab900a12ae1fb8b448953038c0e844a7894e12a62be8b48894f2be4253cb47094f15dc59a44a58a2e1572251c6f50889128624e84a18a62127e5778b44893b0d6c24ec53b168912665998499859212663ce849984fe2cd2247cb45091f25dc06e448b95ce2d12243c127090f2d6c09542c985922cca242c843090b20f4242cb33090b2cd4242c27f059111ee2af8b4488f30bcc59a44778f1e223223acb4908eb2c6c23acaa308eb210c588431d8a360c7618e8b4488e72cbc262447192c611c64ab81d288df1b74237cbbf0db50966597825984b211be01d846d8142075a06ecb4501bb285c57340cd81ba033606681d086cf0d9c59e446b8dba11ae5e386de88d31464234c51b0f910b1e1638b3288cf296c233ca5d03b1119634a84658d3e2d32231cb3708c72ca4231c78f11011186072846181c21f4a1eac71f07a9117e248820088bb1e2c22ec78d1699116e595845b8c2e116644985dc88af2d1c22bc56d0b291156180833288a72ccc229c321058911460da845183920f9a227cb2f089f28ec227c7450ef5022e100808b8116113e23f81d68133084404cc099089f0764227cea9089f073c227ceb5089f3b64227cecb089f3b94227cee1089f3be4227cef5089f0c1c227c305089f3c54227cf13089f3c7c227cf1d089f3ca4227cf27089f10bc227c437089f3cf4227cf3b089f1004227c403089f3d3c227cf4d089f3d6c227cf57089f3d9c227cf631ed90ff64bb83fd87fa2cf2162c2c51665095e5a282579632095a226cb2b089b2d9c01ec03d1655112e4cd844b8dea1b5a134cb3f04d32cf4134c89504d110862108f2e8837106c7bd443788423cc2217c4211e65109e20d8f7c884b264c212c6a30db510867958421841e3cb220dcf77083708447bc441587ba10560e984158f2a1f4a208cb2f082312f4208c4c70823075c208c77b082308441c7c745071d10362808204880f2d1c203c595080f01dc2224405881611121d8c3b11e85100e1d88f4488030ec47a343ff9ea2) (ReplayFast.packedGroup 6 0x34a404cc42d01333d4404ccf490133153404ccfbf01333b0404cceed01332cfc04ccf0f0133394c04ccfe301330c4c04cc4f301333d7c04ccf91013306dc04ccf9901333b6404cc1cd01333f2404cc00901333e1c04cc17b01333dc404cc189013305fc04cc54501332d1c04cc5770133154c04cc58f0133187c04cccff0133152c04ccce70133223c04cc895013313d404cc2d101330b0c04ccf2301333a5c04cc995013308ec04ccd0d01333f4404ccd3701330b6c04cc105013334d404cc01101330b9404ccd5f013335dc04cc58501331bbc04cc4ab0133333404cc4930133285c04cc8bf013322e404ccf7f01333e8404ccd79013330d404cceab0133070c04cc1c9013306d404cc1cb0133362c04ccc3901332cc404ccdf30133075c04ccd5101330f1404ccda30133079c04cc35f0133356c04cc87b0133218404ccdbd0133090c04cce2901331f2404cc7d3013335d404cce710133398c04cc0a9013308cc04ccabd013309fc04ccd890133377404cc1f10133144404ccddf0133367c04ccdef013308d404cc56d0133114404ccdb90133382404cc24d01330bf404cc2370133376c04cccd5013337b404cccef0133381404ccd090133389404cc2d9013338d404ccd330133393404cc2e30133397c04ccd59013339bc04ccd7301333a1404ccd850133002c04ccd9b01333a9c04ccdb501333af404cc2f701333b4c04ccdd901333ba404ccdeb01333bf404cce01013307d404cce2101333c5c04cce330133392404cce5d013339b404cce810133087c04ccea501333ae404ccecf01333b9404ccef901330c1c04ccf1501333c7c04ccf29013310bc04ccf3d0133100404ccf4f01333d6c04ccf6701330264111c5c1044716fc111c31504472c54111ce0d04470dc4111ce1b044707bc111ce310447358c111ce45044735b4111ce5b04473604111ce6b0447365c111ce7d044736c4111c21704470bac111cea30447375c111ceb5044737a4111cecb044737f4111cee10447385c111cef5044738bc111c30504473904111cf1304473964111cf1d044739a4111cf27044739e4111c43704470854111cf3b04473a84111c40304473ac4111cf4d04473b1c111cf5704473b74111cf6304473bc4111cf6d04470bfc111cf7504473c44111c42704473c6c111cf8504473c94111cf8d04471084111cf9504473ce4111cf9d04470ec4111cfa504473d2c111c22104473d54111cfb504473d84111cfbd04473dac111cfc504473dcc111cfcd0447106c111cfd504473e0c111cfdf04473e2c111cfd304473e4c111cfcb04473e6c111cfc304473e8c111cfbb0447088c7d94099839e026676c80999dca026677c8099860e026678a8099965e02663a580999b1a02663a280999c7202666d38099835602667c88099836e02667cc8099839a02667e48099801202667c3809982f602667b880998312026629e80998136026670680999ac6026670d80999ada026671880999b02026672280999b2e026672d80999b620266735809985d6026673e80999bae026610b80999bd2026675180999bfa026675a80998132161e70b85879d96161e7ba85879c5e161e7708587884e161e72085879dea161e7c285879cb2161e18285879f1a161e73485879e26161e7ca85879cf2161e78e85879f3a161e10a85879e4e161e7d285879d42161e21b85878442161e75885879e76161e7da85879d8e161e20185879f7a161e76e85879e9a161e7e285879de2161e7ab85879f9a161e17f85879ec6161e7ea85879e22161e7ef85879e36161e7e985879e4a161e7e585878842161e7e185879e72161e7dd85878762161e7d985879e96161e11185879eaa161e7d185879ec2161e7cd85879ed6161e7c985879ee6161e7c5858788363e0a2c2c1b70b0b07342c2c585166d12ae0e784ab835612ae1cf84ab875e12ae59f84ab866212ae59784ab8c3e12ae27a84ab874e12ae59e84ab81f212ae0ef84ab8b0e12ae255859390da164e598859383aa1de22c3cb2f0b0f2d1c2c3c7450b0f2cd42c3cb450b0f25dc2c3cae70b0f2ba42c3c31d0b0f161c2c9c3950b27000c2c9c3bd0b2715d42ca458b80c61546104855183fe0d0e24484da86632d1c26242ed80c607fa07cc2ed01f30d0c5a340f781ee03e607c8b4a85db073c176c1ab05db0ebc176c39f05db0e9c176cb3d05db15fc176cb2b05db1544176c1df05db2d14176c74505db2cd4176c2ed06630cc459842ed89e60bb62a882ed83560bb61cf82ed967e0bb65a382ed839e0bb61d782ed8c3e0bb627a82ed888a0bb63a282ed966a0bb61d382ed967a0bb62bf82ed96560bb62c582ed863a0bb62c782ed83be0bb65a282ed86be0bb617683318662164e377834685db1d14176cb3505db1d2c176cb4705db2d14176c7c905db1f3c176c75705db09fc176c33105db1bbc176c5a305db2ccc176c36305db164c176c57505db01e417645a3932a168e5a285a38f2a168e1ca85a386f21676555839c8b372a8c1ce458b968e162e2c5859b966a166e3a2859b965e13122cccb450b332cf42ccc1d30b330de42cccae90b3305844644597819e165e07184ee8b27018c273459189b608022c7c6c70b1f1b2427a458b839e162e0d5858b875e162e1cf858b874e162e59e858b8afe162e595858b8aa2162e0e6858b83be162e5a2858b968e))) (q (q (ReplayFast.packedGroup 6 0x31c4157c2b5055f30dc15842a5855e0a961528c0e8df30c745a3437f90060dfa208c4b10821177615485dc89ef13dc59b4415882a2cc226ac80509a9135e26b8b2e8117022c10446f1898a2d1a2ddc64b0b751bae1988b3086070c0418144af895e2cda242c32109090f0e1e18b3684c70c3c1314385870a2cc2129c91d04a50a6e14d8b30889b13145974041889a0102178c2f1166916de2db8b488dcf20cc59a46e5910e2cda371c781165d1b763bf8b2e8dab1dec59746d18efa2cba367c88b166d1b364428b3683e707cc37346c790562cd2361c82d16690da61b48b3c8abb15745a246bd96162d2235cc7ed16651abe5748b448d572bc45a2469f90622cd234ac7f516651a463f98b328d171fbc59946878fa22cc2342c7cf16610006000890c8d0723fc59f467f91f22cfa122c0f5048919ee10789548cf3232c59e45b98b722d22177c2ef166916fe2df8b488cd723f459f466991a22cf2332c00713e9177e2ef8b2a85330a645984335866a2cda2b1c56316890e261c48b448cc72bac5a2432d865a2cda199c333166d178e2f18b2a878f1f24598420d841a0f1a01cc039165519864678b3c8cbf232459e465d919a2cf232dc8c7167912ae0db84aa8caf09c432bc7a11665193e59b864f8dea221a320c8f7167d129e48e8a8c8683129c1a0c341166903fe07980ff81fe07422c3c20d128115862988560895706942c3435b86b612aa2c7c6d70b1f1b7c2c7c1450b1f05b42c7463f892207fa31ec39f087d078e0f18c388c7737446e946399ba2375231bcdd11bad18d67138e2c8c67389c71746319c4e38aa317ce511cad18b67288e588aef15dc733462b8aee39a22a6c54d1e4918a67a48f4a8a97152c7b945458a8a3e0a29fc53f1f15189e6e88dd88c4b37446ed46239c4e38c2310ce271c6518767138e348c33394472d46139ca23972308ce511cbd18362bb8e6a8c1715dc73646098a9a3c9a303c54d1e5118167a48f4c8c073d247a745f98a963dd22fbc5451f0917ce29f8f8c8be337446ee45ef8aee39ba28ec51d1f99004e0098d5c89e713cc7da443988723ef2008c0111aed17b63a585ed8e8207622f5c4810bd707a410345e9836617a60e281d68a6701d4299c06102550d6e299835b86b62d122f3cb47098917965a385e58ada16522e5cb450b9725c42e5c80115d917162e585c58b8a2d322f0c06b0bc301b446345c78216171a2eecb350bbb03fc2eec2b305e7139417945cd825e171e15482088b7b0c742dec51915cd16ee07285bb8ca616ee09285b580c62caa076cb3101db03b419345618ac22d122d8c7250b631c640ec45af81b204922d5cb310b571f442d5c0c70f91169e402832c8b472a8c5a445a183d208022c9c0e703a1163e06b81d28b1707fc2c5c1c507010c0e17d83038606162e5a4858b9666162e5518b0e8b0f03ec0ec4585832610fa2bcc1b703b112765a4849d8ada2cd2185c0c707c50b460c182d181b6049206ac0d503a10ab63c887d284931684124cb4904931274124c243161d091e34d82478d46074a121c30b0487214c599423b968a08ee24d855c844f2cc4113c7d3044f2f7c3e542258ef22cba0f3c6f503cf1be41964147828e0742082c22519a900460088013820a004e1138013846e004e1268013846a004e0f880138466004e121801383ce004e0f180139872004e6198013802608ee69b823b9a5208ee160823b821632ca113c227047708e411dc013047734dc11dc24919a9089e00982279a72089e16d82279a6e089e1238d0c844b0894113c027044f0b0466b4225844e08960f18225987208960f3822584860896119822583e2089611a8225849a08960138cb883c7078c112c22504770a9411dcbfb04772fe411dc2ad0477302c11dcb591819004e11d801380260b4616182d199ce0b4667282d185a215e667f8b8e8aef15dc2bccb350af315e42c2cb370b0b398c2c2c3031cc115de2bb858596921616731858590a239822bcce630af30c8473045779cc615de1878e608a9b3c842a6c20d1e45152e7b7854b800e3dc22a2cf810a8b124c7bf453f9f0e14fe0048f888a3b147429fcb350a7f2d1c29fcfc90a7f0d047e3451d9f9214762538fc689e7152c5a344399f6e10e67dc8439887212ae24e8b488873153421cc57916890cc6135829a852b075c14ac3e7052b11fc28541df95d2077e0b088ca83570a54598419987ce0ce207cc07903a102660d58099839e02661d78099873e02661d38099967a026604c80f9965603e62c080f98a7e2d1a04cc1df013303e404cc33101332cbc04cc09903331d140cccb350333066421ccb47087306dc21ccb450873073421cc4ab08732ccc21cc475087315b421cc009087310e4279c3a709e72cf4279c97709e710b4279c59509e70c74279c4fb09e70e74279c35b09e72a8c2df44ab801212ae04c858a88731ffc21cc58b16650f161ad83c595460c920ccc1df03332d140ccc1b7033307340cccb37033314740cc435f83da0d7e0f28b4a84473a5c111c8951d31062675481899d56062645a818991522d3204ccdd10133073c04cc1ab01330ebc04cc39f01330e9c04ccb3d01330cc404ccb2f0133160404ccc0d01330ab404cc1e301331d2c04ccd8d01331d1404cce3901332cd404ccda70133077c04ccb45013303e404cc97701333cdc04cc4390133) (ReplayFast.packedGroup 6 0x9447cb477d9db21df676b877d8eea1df646b8b4c83d735940f5c1eb1ac519360dd864d838219360de864d878e19363268b2a86df26941b7477b8416119a3bcc09303ad1d961d387648eef043c16447759db21dd64718ed68ee7136c16247719546160a3b2c3af0ecb0e7c3b2c765167d13fe27f87719556160a3b7cb2f0edf28ec3b7c7450da11d9e07887678e8a1d6a3b2cb3d0ecb17ec3b2c8930cb51d8e55581d28eb7283c3ad476184da09923adca1503b11d6608481d88ea72a443a9ca150e97224433244238e962d121acc35908451d3e4878b4c891b1234595419f8916067e0cf839c8e9b224c59f4741968a1d064ba80dc891b17ec22c4483935e1d021c1c07505990d7e246835f8906075a0f6c44503db2e9c22141db83b607b61af81d683cb021c0f2c1db03cb075c0f2c1ed03cb07941c1474b953e1d2e50786ae8e93283c3a4caa90cc51c9659a872586821c9624e87248e8326b40e947319d761cc675b87318e0a1cc239fc4ef08891cee24982048e6f23640e947319d9e1cc676587319dca1cc677087318c5a1cc631587319e2a1cc678987318e121cc631c87319ec618ca29cc53908f5127641b849d90861272394c5690e5315cc393cb490e4f20f459a47258f221a7a389c4db040d051632081458cd605160a2871382d6074a388c2090e232dbc103461180d6184624a81fe816b02b405ac0b508b906a634181a9835219022fccec51dbd17ce7628eda8be33a7475642339d3a3aca10ac233042917be308821484271844109453f9bf217e215fcdf9057d0ac61588de4855f0abc6f245139afa364a279cd7d1b3110e66aa8d68849b35546b74235846a0932119c233082317cc208c5f1082317bc158c2b1070f14fc1c3c51303e307c427942df898a10420f8c43903e307c416f42d792e20e1a0f8c23705ad078e0f181f08c77078c31d410583c60412386c1e30e1908ce0f182328be7078c2f945f183c617c22f7c1e30bdd0ac60f182b08a7f078c29f451383c6144a279c1e309e510e60f1843885bf078c16f42d783c60b5a210c1e30841109e0f18426846f078c11b470b83c61c2a160c1e305811ace4d986b28c0326cc300470f94ca1d4a215cab90f4910a655c873686b310ac214423988560d62082c10504711c360828cee8e17041438642c185821c2a31dc2c10c7510862108cea884f109c67541f183e233aa386c42119e11c2e2138cf08c7707c4678423783e208da28ec51d1fa908867cf82208c6b3e7431a440388063e52319c6331f290ec61d8863a8c6318c431d470987623d6a383c6311eb507d677581f48c5f3bac31747059dd218ba381cebf1da51c0675e8ed28c4f3afc76a400b80163a9a306c6271d4d0bae30682ea8c3b183430e460b8c1618722bbcdef1c1110de6f78e0a8153369405442db9b4a15da008c0111b150b0e16182da847308e421b4421884233420f8c1f119a1109e0f884268dff3f647ee42a598160a9237dcc0d0549106e605841a8c6f303420d440188023e4a17ec2fd0c6d18ee17e8f5c8c730bf47ab42f785ee3d5231bc2f71eb107c60f88cb8820b07c4082442183e2108228ecfc50a3908867d382208c6b3e9411044039ed2100a319cf6708050ec678c83b08c633c5c1d841f59dfe07d2317cefd03e90c1e77d83068c5b3be418343059dee0c12315cef506090bfe77982fe8c533bc417f400b9d0e002a313ce850015087e741821e8c4b3a0410f42179cfe085a311ce7d042d085673d82148c4339e410a42139cea084a175ce4f05d5187672682ea85d3392c17446199c920ba2173ce4705cd184e72282e685bb390c16e42d39c820b72119c23305a5184671e82d2846708cc71f460d9c4a1872305ce230c39182671086208c0f387c31046059c3a188a301ce1b0c4517e670c86328bef385c31945f38be618d215fce130c6908ce11982be8be73854119c2331bed17c66fd82338466378a2f7c2331bcd02a66de80a88aef36fc05442bb9b760aea2a6cdb905750ae66db82b88a9736d415c42b59b660ad22a2cdb105690ac62a282b0855f36b4158423384660aba2a2cdaf046708cc6c8453f9b2a08ce1198d7a8a2735fc119c2331acd13ce6b582338466354a21cc2331aad0b9669a82e485c734cc17142df88720b7a126cd2f05bd08ce119824c887308cc69842db9a1e0b6a21bcd0d05b50b6668582d8885f342416c42d7885e0b5a11acd0505ad08ce1198234885f341c119c23319d108de1198cec820b08dc08242c185820412119c233199d109e6698233846632da210c2331975078e0f1851286273f8418942a597f20a9220dcbfb0549088621c8221844213ca201c4030be51006200853e8807100c2fb440188021512201c403084d1006200841a88073db42fc44019ed6152a1d8c3b10c050bf617e860485ef0bdc31443b18842100217ec2fd08050bde17b83b08843108479e42fd85fa3cea17bc2f71e7110862a6842e85fb0bf421b42f785ee10822a6cf1f0c0d0bf678e860885ef3c6c2a642eb8c2217ba174c6130c150b9e30c860c85bb18b431542d38c5e15da15fce110c6102a605485f085770bf431242b985ee189a15ac2eb0c6d0ac61748638855f18ec157cdab05cd093669682dc846b340c16941f183e20932119c233057d07c60f8823484670abc15d41f1846607c2157c2b9055f)) (q (ReplayFast.packedGroup 6 0x14ee25c853a918f187c59748bf8f86099225fc50b097f12fc1f3489d8dae227645f86de90470e5436d478380760df2212c4250f071f5c3c1c7bd0f07266436b4559892615662ac848a8e630c3c398c3090dc91c262ca8b468c772d1c31dc49d076909163c182448823208c208c89d0e610e1e44e838790461c2217ec89d05f9072e0e583878f0610420f8c78303e3072c1c340a9839602a63c181f08023004405442db80220b6a0f1c78303c5109e3c1863a88431e0c21042e58f06109a11bc783046d0b063c182c0849b072c1264105820a0b92386c7830e1918c644e8630842b072c10ac78304290ec644e83b08807208c2014439839610e2319c8230c65100641184008e0f22743834639913a18e217bc89d05ed0ac63c182b183960ac2462c1cb1ab1230e0e58d5a8027004c6ba40e981d22cc2460c073118301dc06648bf819222fe0b681d28bfb17f431f4617967e185e30b87f48ef3028c3bc48bd863a22f61a083b486cb0d9459948b98e8622e639c8b4c916f0d6c45bcaa30671229646d88a591a62d32451cb4911472a8c35e437d814a0df2450cb311143146414e46c3966a1b0e36188a197ba1b1a026c04d0b7d1cde4138b2a8caf3b6432bc8e11dad17ce59b85f383060cb22c3c7370a5d06fe0d881bf837e075a161c88f0b0d09de1e885f2847f09dc11fc6571669004600980119af20042082c783020b041411fccff047f08fc16143d19dda0f461e88eee913b3cd444ec3f91e6d208e7c884c68027004c0e5c82303972cac0e5cd510397072c6a7482390462276597889d9aa222763918d4e9047353c411c1c11aa10b0e38682c2867f0cfc411c8231679226e55081d2829f05440a7c14f0a4922661fb863c912f081c44bcb6f0411172e55185ca911701ac445c3f30261131e2638b4686933a5c1a4c3491d310bce1798b34911308ac59a4887906e2232442c55b091506660cc8b488e17144c15740e981d20fc2160c2c10e17009c385488391d6220e47385e2818b178c062c0c50a491eb655187ac91030fe431e48738d8621ce06b869e90d721ac59a4533968a14ce299887387ca11ea435c38f0d3d216e396869090a3127c428cbef07391d860d98760909f17a4427c09304b5090e18782428bdb13942f6c5ed05dd212e2f08200908f0acc10048458a6e096a41fc26d05310fee55486ae84770fec11d483b8c2a20ee38d82249073034c1ae48338dae20ce06186da90631854418c6530dad199644f866482972cc40a5c3dd029710540a5c14b078d1dee7cc877b8ef63e5a384cebb0e133b3c384cee50e1318b4384c62f0e133c54384c70910631cc4418c63310633a84418cf6310631884418c63910630b4c418cf13106317dc418c62b106337f4418cee1106337a4418cecb10631514418ceb51063365c418ceab10633aa4418c8b30c1d20be787882f875e3c323bdc77b04a120b6755882d974a3aa21a8ce9706a30d4474c46a781a21a9e13286a7804204aa122c70d048b339c122cce5048b1a9c12246a599ce1a963528ce48d430b4c350cd970d4317dc350c6a11bf904066598101820232d2122cccd048b18ec122c24519650f4676c83d197563b5a122cccd048b18ec122c70d048b32d4122cce5048b0f44122482b895a20ae08486d48ba3106c2e8c5d1054920a6598882983860fc2413cb3f104f186c3fa48239d2e208e44d8e9890432264332481580d6205240fc4cd103f06841c842458cda091240dcb351037099440dc2ef103700c440dc23110330ca42f64817971e05a240ac3fb0249203e07f812a90172a8c34848079966201e3368cb48fef2ccc3fbc0ff0fef0b243fbc54103a11a76353869c8feb2cfc3fac9110f991fa638d8b2a8d3b12ec34ec69d0fd3083c0e941c7838e1fa60e187e98fd2089233bc677025d1fce554849e8fe3122c3f8cbe30d551fbe0e182ec8fdb225c2c347eb81ca1fae07087eb8dae1fa630a8b2a86df0dbc1c847e3897611e23f0c39f167d1f7e07e86908fbb2a7c355424384862d222bec6770afb15f40e8472d8e661cb23ecc493040d1f5e32187d78caa074a2e7c5cf09591f4e03882c88fa335943e8c1e11ac51f3e7a887cf9ea61f3e20787cf882e07421afc06b06bf0d7c0ff472d8e5a07623e6c8930c811f2e1f985268f9325643e4c965048d09c613887c984d60f8a3dec1d30f7b091c3dec6430dbd1eb65a487ad86022cd23d5c2470f572cd43d5c1d30f5709ac3d5c69d08f11e9e35387a78d3a074a165c69305951a862a28de881971ae4065c0cb0d211a5e34b86a18d422d3219fce97067f0cfc74c421d9b1e087610e8d8c85971a645a6415f9666057e555815f82be1ae212ec25d05970b2c59a47a5907a1e9627887a5966a1e9618b825a8f470f9c3d1c25108e916de59f85b7932a16de30f85b78dc20d560ba852e84ab125412ac4c304ab0d5459e406780ce095224ccb4909330c3c2db44858932121624287a1861e2d22307cd8f0c1f17b46c643618c1e0d861b086d48b232d742c8c1c90b210d0e1048343868607fa03acb3100eb2ccc03ac57500eb09ac03ac4d300eb099403ac52100eb148c03ac4db00eb0b3403ac25b00eb007403ac07503a11e7e036879f83661e7e0e2879f89b6022a3c4c2470dbd1e1e123846a8f0730cc3c1c06d18691e066ef878184fe37823bfcf990eff) (ReplayFast.packedGroup 6 0x216e42d8b32928f1be44a3c4910ab9251604d820683f707ec16349439d86250e4168ec092832d1c261493f89221fba393c61b0a19019637c806580ca1c9a39fcb2f0e7f187c1124727968a1c9e24888fa8a1b01ac286c50d167902262b6849680cb0194044cb3701131bd4044c6f901130ed4044cb4701130224393c4c30e4f2cfc393c61f0e4f131459743bf927a0efe07383bf81a20efe07f83bf877a049a147c56b051f15d439340898f8a02265a38089927e02260328089966e022604f80898f7e02263dc80898f8a02263e38089968e02264a0808981a202260738089851e022637b808990c2022643c80898986022659f8089925a02260ff808984120226249808981120efe26d83bf83c20efe59983bf8d220efe55f83bf95860efe55183bf877e1cfe5a4873f877a1cfa4a0c06512832cdc4a0cb4712831f144a0c93f128321844a0c9411287130c59f4941968e250654889418f8e25063e289418f7225063df89418df2250649689419282250e5978943897a250e04889438366250e2f489438116250e10889438616250e22b8b4881230a84048c209012302440ff4941899e25060dd8941854225060ff8941841202460488941807e075a49fc4c7127f1314112493d824a24f609788c381e60ef2286c06d0a1b018c286c50d0a491c8e0d68390861707bc185c1e906151c7e03186c78a1a178235bcb350d6f0e3c35bc2470d6f1b9c35bcbe90d8d11861c786d4832b2d1c261406580ca06560ca832c88af2d1c22bc8bd08af0ed4200c56d10d501960328401968e1312032c6f900cb2d1c032c6ef00cb21a4032c87b00cb0654032c7c500cb1ee4032c7bf00cb131c032c22500cb1184032c40100cb0d04032c83b00cb2cac032c06300cb0494032c12f00cb019422bc6b708af0f8c22bc3eb08af115c38fc5750e3f03fc38fcb490e3f074438fc0f50b851186230871f90762caa200c6f907690e1e111838684431004110401380263622082c1051185075639181d5965607560ea871f8e3e2cc237bc6f7127b065459b41df92b6077a03ac57300e9079603e81e4838f06ec0e346a78d4e2cc21b0c361165d1e9642187a492770ab4598492d80c624b248cc0db12310d3e1a78b3088ab115459b48fd8f1e23f23b0c76116611fae06d87ea907720ec597423b84762d1205ac1230169156637c855891c7238c59b493984fe0bd249bcb45126f117c49bc491126f0af423d49019d8e2406764890192023b0a49acfbf126b3f4428e493387ee24ce1fc8388926310b42df492f907a247a496c06d125b01ac496c45b167915865a2856187ee1582197c7fb065d24a65998929906e24a20abc65d02af055c32d492b8b7224ae5cf85be92531e440b249279d6a249e75889279d96249e76389279dce202a111c33f0447088c59f4787848e1e1e3c389278db6249e4ca83dc9243070c49045578926155e2ab87f0924b2cdc492c6fd12472cdc491c8370dc92486132892180c61732197c32f1665193632681fe923f2d2448fc30f06491ff659b87fd8ffa247e42186e48b97172c5a2491b9bbe246e11f8de080cb0494032c065025d1dce3b98b3281830594060c0c10d292466598891981ca246606c89198fd20f1a2aac35b0aab15541ce49158eb62bca486c493121b124424544bf810212fe24484be92033b04480c82d0be1202e771880b860e202e480880a92170e645a54909837214ba483c4191695241633c890597da197a417cb3f105f186c297480b91b6202e417880b9e260ec2185c80b1665030e061830a828f124c0a3c4910d5d04f609e814692070c1c481c3b112073c4c480c62b12030c14480c3d11db923fe298856691fb1254285477184560ca220bc391081f105c20745c38ee22cca207c40f0b87120c2e1c00303a111762e4845d8b861172191c71b06451f4e03987d280cf019c59e48fb968a23ee1fb855c86f72cfc1bdc89306f5237646e8b4491f3007c0e848f7874e23d61f9843e91e72cbc479c5af0da90596348816582ca1a52055c65b015702ac33448f1813623c604a833891df0ebc21f40618aba0186030856291db3d94476c3ff05ed12ee67384bb99ca12ee35284bb89762cd223ec1d708fb11f4476c52d0ac50ca63078329903e0ca2385c2d30e170b74385ce390e170afc385c84f0e1523ae6c688eb8c1e23ae40f88eb80760ca2462c4011f3522ce65988b381ea32d2171c2e31189213e6c7884f8e8e36321d8cf1507630ec4427c63911d50d461a88eaa86fb09d4132435191663aa2052c1b3014b0714052c0a506a30df442740e9966203a60e180e8867f0d4419fc33f165523ae7b1863291d33594474c72d1ac516be38f85af8e3616be2da81fe88a3018c2d742ed88a20bb2473c0630fd11e6659887998f3207623eeca0f0fb9238e18483348f03377c3c0cde10f031e04471c79d166923863c98686903f363c40fcd8d04631d1c118c23116691e661a587998f321a1a361cb350d872aac361caa90d87091c361c38f0d851fc63f88b448af3207c2bcc5790999237e48888ce91bb12442ae48db9f42236e1fa8634915f3aac457c8af1d51235e59988d78f221a5246ac2fb066d234e2d9850a888313bc22048d184de234627783a286ab0d5436d48cf89862cfa466c9c5087d232e4218b32919320dc464c83d11932ccc464c5311691)))) (q (q (q (ReplayFast.packedGroup 6 0x8a6235822989862cfa0c8c3fd03231bdc0c8c19104532564114c3dd045311ac4674191888e06460c8890a80e7096c039cb3300e72d14039c07304531ddc16b4073968a01ce402807380e608a637b8229832612ba039c0ff00e70014039cb4500e70ff4039c80500e70cec039c43f00e70e9c039cb3d00e70064039c37900e72a7c039c79b00e70d1c039c4db00e72cac039c0091345005e00680179666005e2c680178a32005e5a280178516005e29180178526005e2908017802e01ce0398229845208b6159822d845a08be1fe822f81fe08be117826186761012117c805045f1bdc117c40b045f064c117c92f0dc908b617a822d88f208b63c1822d80961702114cb3304532014114c2c904530cac114c73104531a3c4b44073802e01ce0068073966601ce28c8073968a01ce4028073852601ce18e807386b601ce15e8073894201ce00c8073892601ce59e807380e608a61fe8962802f003400bc519002f0a2c00bc291002f148c00bc31d002f005c114c897167901ce1fc807392e201ce1d3807384c2142a00bcb33002f2d1400bc805002f006400bc3f9002f25b400bc35b002f096c00bc2c7002f0cac00bc40501fd00362c6800d8a3200365a2800d900a0036145800d85220036291800d85260036290800d863a003600b800d80e6003659e800d803200361ad800d954600365a4800d801a08a641b8229861e08a647e822985ea08a645b82298f0608a6114822d92ea08b61fc812a84532d14114c80504531564103400d8a3200365a2800d900a0036148800d801a08a61fc82298ab208a60ff8229805608a62618229967e08a630f8229930a2582015cb2f0989003628c800d968a003618e800d900a0036039800d967a003600c800d954600365a4800d9552003600b800d85220036290800d801a00ae4ba802b891600ae2ac802b942a00ae0158229933e1bba015c1ff0057081c015c6ef00570adc015c94f00571b94015c3010057263c015cb3500571e44015c38f005726a4015c86b00571b9c015c651005705dc060401990a22d12006c519001b2d14006caa3001b0d6c006c293001b005c006c12b001b1634006c28b001b148c006c9ad001b003400cc8f906490036149800d8a46003628c800d968a00362c6800d802e0036095800d824a00364d6800d966a0036551800d969200360068019900a006614580198a42006601580198602006618c80198c9e006631e8019967e00662228019809600661778019887e006600c8229920e08a61168229845208be11789b1843226c60eb89b1965e26c630f89b1949626c623f88f2935b1e444d6c519135b2d144d6c017135b20144d6c31d135b26b44d8c347165526b632989ad8faa26b638d89ad965e13124d5c1770dcd268e32989a38b621f5247ecb4911fb20dc47ec30f11fb247c47cc04b08f10f161fe89a283030e9c0c0c3f3087d01ce148861080a30e9c47e40178522005e00b8051967a014624a805180d607fa025c079009701cc47c40178a32005e5a28017900a005e19580178dee005e2c680178516005e1488017863a005e4d580178412005e1038017802e012e249804b893e012e0c9804b9246012e23c804b85ea012e02c804b8302012e00a804b878a012e45b804b80a2012e0258b4a935714644d5cb4513570cac4d5c6f7135716344d5c80513570a2c4d5c52113570c744d5c9ab135b064c4d6cbef135b248c4d6c49f135b0bd44d6c783116d26ae28c89ab968a26ae40289ab865626ae2c689ab851626ae14889ab8a4226ae18e89ab8ab226ae1ce89ab83fe26ae45b89ab8f0626ae17a89ab8f2226ae4c789ab92c226a63ea89a980c61fa23d0c25b0f43081c3d0c35b0f43124c24f432b900a0cae4bd832b86561e824d3c4db112d268e035812493430e3c392439b873610fa4cfc3370dc926660f0868a9327104c2224317862e11e2429cb4510a72a8c429cb1b07390c5e18b8853861e214e599885390a62d224c7cb2f09891eb61c287ac86470c8c598498d87ee11424c5c0630249262630a89878a1a2cfa195c32b130f1bdc4c3c805130f2c6c4c3c4af130f25ec4c3cb35130f214c4c3c317166526163f789838fd214324c0c5bf12ff13ec221494f929e07824becb4712fb15ac1da49618ca625860318b2a92bf1bdc4afc32b0d9d149e4ad852792c2149e4af85278a4e2cf24bdc6f712f70cac37249798ffe25e655586ae92ef0fe44bbc185087d24164828b3c91ff0fdc47f497389de11121e1c7ff078525be0c2874e92d70fac106474f88861d3e21f874f87d613ba33cc2a9025d02fe59e80bf912602fe33c80bf8cd202fe05f874f8bea1d3a4b4c3fd02551cde031873780d61cda4b2c61f0dad1cde39b8b3c92c701ac0944711965e1c460dd87118e22258e26d84b892bb2cc44aec26b12bb1bac06ac0ed01a925560c5844892a711a45a34951925a2cfa4a7c0090e59252e26d894b83c21a424a3c7c7128f1f144a3c7b9128f1efc4a3c94712972b0c4a5c94b129f253c4a8cb3f12a324b44a8c49112a32d1c4a8c45f12a312c44a8c1c512a317a44a8c4db12a307844a8c38112a3026c4a8cb3312a31a444a8c84312a312744a8cb4912a30c3c19c494f968e130a4a5c94b0c7d253624881fe92972d1c4a5c7c712971f144a5c92d12972cfc2614949872a1b5a4a3c3f7128d) (ReplayFast.packedGroup 6 0x136c07ac4c301eb2cfc07ac4c501eb2cbc07ac61f01eb098407ac7b301eb086407ac6f701eb219c07ac12f01eb1d3c07ac0f50d2908660f0821989b6086636b821988d608664ce8219856e086610c82c380760a5215bc9290f0d086610c8b3484c312c4130c4db04c32ccc130c4c304c32cfc130c4c504c32cbc130c61f04c30d34130c7d504c321e4130c79104c30a54130c6d704c311ac130cb3504c300ec130c99d04331a7417741918c3e06464b0819180c6260a0bec61f02fb14040bec1ff02fb25844c24159872a0b0a04bc519012f2d1404bc00d012f2c9c04bcb1b012f2d2404bc191012f025c0acc41d02b305f40acc3cb02b32cfc0acc44302b30a440acc4c702b313140acc58d02b313ec0acc50102b32cbc0acc5bf02b316e40acc1ff02b32e7c0acc31b02b3056459941918a46064628c8191968a064600681918322086658d8219969208665928219900a08661cc821989d2086620c82198b1a08662df821986b60866285821989260eda04bc291012f025c10cc20904330864130cb3d04c31314130cb2f04c3130c130cb3f045f01b4117c063045f2584117cb2b045f1c6c22d422d966608b6166822d973e0b1a10cc2910431086e3a48b4482b32cd40acc31d02b314640acc21b02b30564116c503045b1b5430f41598e8a056210dc79104372d1410dc80504371f0c4d44159863a056629181598522056628c8159968a0566006815983220566402815982b2086e10c8b3c82b31cf40accb4502b31d6c0acc75302b3198c0accaa9071d025e28c8097968a025e00680978a42025e14980978a46025e04b8159963605665a48159964e0566258815989b605665998159900a05660c28159830205660b48159902e056659e8159845205662728159966a056607b8159906e05663c881598dce05664a581598a0605665548159965e05662638159898605661c78159869605663a98b3e812f146404bcb45012f003404bcb1b012f2d2404bcb25012f12c404bc521012f136c04bcb33012f0c7404bc291012f0a2c04bc805012f025c0acc1e502b32cac0acc4c302b313140acc58d02b32cfc0accb2f02b31c6c0acc21b02b31edc0acc79102b314340acc1ff02b30564116c501045b0bbc116c03b052908a61f089928437131410dcb2f04371c6c10dc7d50ca5086624a821980d607fa0c8cb2703232c6c0c8cb4903230fe40c8c14d032313bc0c8c19104332cf410cc3a70433061421f4191800606460a6819187f206464ba819192b606464bb8191875e06461cf81918866064659f8191868e06461ca8191965606461bd84c6829b0fe40a6c1850889007e00f8478821f2d24087c085021f15a40cc40f7966a03de41b80f78f2203de1ed80f7839a1b9a024c99d048d00a65238752801f231c59f400d801a003e599800f8a42003e28c800f968a003e402800f801e00a62ac8029852200a6103802989b612c2007c049001f1464007cb45001f003c014c00d00532ccc014c80500530a4c014c521005300a407bc96d01ef273407bcb3d01ef0f1407bc19301ef118c38840298a3200a65a2802987fa00a60078029900a00a601480f780e603de21f850480e71bdc039c193063d00a60078029801a00a659980298a3200a65a28029900a00a61458029852200a62908029863a00a63c78029965e00a60148073865601ce3d0807389b612e2014c00f00531e3c014cb2f00530124014c51900532d14014c3fd00530034014cb3300531634014c80500530a2c014c2910053148c014c29300531484014c31d00530f14014c12b00530494014c34700532cf4014c0ff005301a4014cb2b00530064014c9670053256c014c00500531014014c1d300532d24014ca9f005300a4039c86100e701cc07bcb3501ef03dc087c7a1021f0bd4087c21b09b503de59a80f781fe03de59780f7862203de22280f7809603de20480f785de03de10c80f680e7191c039cb4900e7148c039c31d00e71e6c039c7d500e716c4039caf500e72934039c4cd00e7103c22240298a3200a65a2802987fa00a62918029801a00a65998029852600a60248029825600a607f8029880a00a65a48029900a00a614880298b1a00a61458029888a00a6025802980e600a6014833680e712bc039c6e500e70c5c59a40498a3201265a28049809201ce087838a80930034024cb3300930a2c024c52100930124039c2cd00e7136c25840498a3201265a28049900a01260078049863a01263a08049967a01264b88049874e01261fc8049865610fa007c00f00930034024c51900932d14024c80500930a2c024c29100930a4c024c31d00930124039c2c900e70d6c039c01900e7184459e404987fa01261958049871604aa007c00d001f2ccc007c519001f2d14007c291001f0a4c007c00f00930cac024c33b00532d14014c32b00530ff4014c2b3005310fc014c2070a01005e23f8206801f0034007cb33001f1464007c28b001f0a44007c31d001f003c00bc2bd002f2d1400bc8050f41003e145800f801a003e12d800f801e005e00b8029969200a659980298b1a00a628c8029968a00a62918029852600a62908029863a00a60398029966a00a617a802988f200a60248029809600a600a8029805205361fe814d81fe05362ee814d800a05360a68191832208a6222822992b208a637a822987ba)) (q (ReplayFast.packedGroup 6 0x10da2d8c33f1bd116b61118ea08b4f00b478840138026367a082c1051ae5168e0098da08b270cfc6f54589867e37b2294c2231d45143e1118ea48a0b00b478944e9805a3c52264c1051ae1128637c84a18a321a1a24dc1b5093707240eb44778f8208920dec1bd03fd118e1da808c806300c4231c03305e91046068859287631c841d8c71703b10c4601683119d760c4675b83119da20c4677283118c5a0c460fa831187620c4620883119e260c464a18310889b136c1c1444984d61026598840981b6099206ac0d5064d0e0e1c1825a880325b406e43fd9d620ff676383ab805a0eaa1f4c2cd16610f161d788cc87573b8c4814349966a0d2613a82db966a0b6e09d8478843b0e3c10ec8b111710046009801185b6004610e8011966a00460088349909e36a210ec013043b0b6c10ec011043b08746d34013820a004e6bc8012867f1e0419fc91b1661088e111833f967a0cfe19f834986922cfa16dcd9f05b50e3638e838d95220f1a1bfc4ef03d90dde4ba8914820b04141b4cd2b06d31bdc69443498a1e0d261a48b2a86cf0ebc32d43599d960d6675883599dce0d66763835983ea202a1a2c395050d0cbe3ca8684800300045a6432391b614720d7c1b9035f06bc288428791b214ba129c3af04a70e7c129cb3f04a7187c27a401b8df6006e00d863684333aec10ccecf04333b4410ccec1043320b475a4195899206560ac81d281e3224c0a2406f896201be25e81d680cf1854033c7210449013e112804f81e21b42016cf0f005b0ebc786402b832a2cfa00ec01d00572d24015c9cb0057019c015c38d00572cf4015c06b005700ac016c02d009f013c037c1c103fd013e0c9804f8432013e598804f80ce013e1c6804f967a013e1f9804f8056013e1e385ba805b124c016c49b071100ae0c9802b871a00ae59e802b968e00ae37c802b847600ae015802d937a00b64e7802d917a00b618183368057064c015c01d00572d24015cb4700570e34015cb3d005726f4015c9cf00572cd4015c02d005700ac027c6f9009f22f4027c23b009f2af4027c391009f090c027c83d066500ae5a3802b832600ae10c802b966200ae197802b80ce00ae1c6802b967a00ae1f9802b805a00ae249802b881200ae035802b875600ae1b3802b923200ae294802b864600ae595802b84a600ae1a2802b865a00ae285802b859200ae015837e805b0864016cb31005b064c016c01d005b2d24016c067005b0e34016cb3d005b0fcc016c9cb005b00b4027c389009f0ddc027c3c70b7500b610c802d966200b6197802d832600b600e802d968e00b61c6802d967a00b61f9802d80d600b61d5802d937a00b637c802d892a00b6204802d86d200b64aa802d80de00b6027802d917a00b61da802d813e00b603b802d819a00b6143802d911600b62c4802d805a0d621c6cb4711bd019e5a3806780ce0e3659e838d92220e3659f84c280cf0e34033c067078b0cbc1e2c219078b2cc41e2c193078b187c1e2c5a7078b2d141e2c377078b131c1e2c225078b21c41d2438d967e0f4a197cb2f00cf13145a3401d968e007600e8067967a237a00ec495003b0074033cb4700cf0864033cb3100cf064c033c4d500cf1004033cb3d00cf0fcc033c32f0789007610c801d966200765a3801d832600761f4801d8802007659e801d87e600761d5801d80d600761fe801d86ce007637c801d80ba007600e8067967e019e48b8067898a019e59780678812019e285806792aa019e2d98336803b2cf400ec067003b112400ecb2b003b13bc00ec38d003b14a400ec01d024d1006488840088132744204c5bb08130a4c200c4c3167d0ff65a383fd83260ff646f83fd876a0ff659e83fd87560ff622483fd8b520cda1f4c3e907fb125459e43e9968e237a1c6c38d16610f165a283c5875e0f1624883c588f60f161e283e9922e0fa659f84c2878b142c1e2c5ad08910e36191838d8c9a2cba1bbc1c106ed0e2e0e083f084332d1c1c5404b81fe012e02582188717130c1c5cb3f0717245c1c5c91107172cf41c5c3af071712541c5c50b071712c41c5c06b0b15057e0af838b8196074a19ecb45067b1ffc42941d58da2075611281d5833a0e3a0e0c1c103ab0754597432580d60c96036890480931b5c024c04908d50c760c287ca86332cbc18cc76906331d5c18cc76b11e50c5e598831781c220a2188ceb1062318ac188cecd1dc1065e41e8476829311ac0a4c6d7029305240cb42cd8ff20e32164cb47096100ae19e802b83fe00ae473802a8587044442342b7966a0ade71b82b7909e1a82149c99b12c90a4659a8291871e0a464d5886a843315d423c400d84320036006832c85170d04145c56d07c509861a084008433003410cc193166d064617d8191860206462d18b3281eb187c2264097836e025e0d6869e801b1464006cb45001b0a2c006c291001b148c006c293001b1484006c31d001b2014006c00d012f2c6c04bcb25012f2c9c04bcb49012f025c07ac4c301eb131407ac4b101eb163407acb3f01eb2cbc07ac61f01eb05f407ac19101eb082407ac26101eb086407ac6ef01e90986258826183c2098626d82618986098659f8261898a098659782618c3e09863e182618f6e098632c8261869a0986431826190f2098614a82618182098615b8261807609861f482ee81eb12c407ac1e101eb) (ReplayFast.packedGroup 6 0x2d14026cb21009b1244026c04d027f070409fcbc5027f2cac09fc06303fd01365a3804d809a04fe437813f965e0d32026cb47009b2d24026c4b1009b192c026cb45009b1244026c0e5009b14cc026c13f009b0b0c026c6f9009b0034026c515009b145c026c4a1009b0fa4026c797009b2cd4026c56d009b1394026c2f3009b194c026c961009b16ec026c169009b0c6c026cb2b009b0e04026c54f009b117c026c1e5009b013428542c3968e0b0e1da82c386820b0e2b682c38d820f6a09fcb45027f2ccc09fc531027f18dc09fc563027f145409fc4a1027f136c09fc7b7027f0c5409fc2c3027f2cd409fc79d045904f630f822481ef2d1c07bc4c501ef192c07bc7b301ef2f1407bcb2b01ef1f0c07bc7c101ef2cdc07bcb4701ef151c07bcb1b01ef2d2407bc3ad01ef04fc07bc31301ef15bc07bcfd101ef039407bc77101ef2cf407bc6d301ef3efc07bc51d01ef061407bcd7901ef114407bcb2f01ef192c07bc18501ef08a407bc77101ef2cf407bcf5f01ef39c407bcb3701ef0fe407bc3eb01ef04f407bc35901ed1ece5a387b3898a1ece59b87b3968e1ece2a387b396361ece5a487b3875a1ece09f87b386261ece2b787b39fa21ece07287b38c961ece3b887b3967a1ece36987b39f7e1ece28e87b3830a1ece11487b3900a1ece6bc87b39ebe1ece3d9881d830a16ea3d9c64b0f6706143d9ce710f672cdc3d9c3eb0f6704f43d9c3590f671e443d9c8370f6720743d9c6f90f6520761da881d85161b021acc3eb06b3369c1accb2f06b312c41accb3306b30d6440ecdf3103b003440ec97d103b12f440ec3bd103b03fc40ec4db0e7709bc116413f81ca04fe325813f8ee204fe59e813f8a8e04fe369813f830a04fe58d813f969204fe258813f900a04fe262813f8ada04fe597813f898e04fe261813f897a04fe1da813f967e04fe37c813f801a04fe30f813f827e1cee343873b903a1b52369c1850da70fdc369c8990da72b7c369cae30da710fc369cb3f0da70ebc3634547830a151e5a2854787ee16ea1d6cb35075b2d1c1d6c771075b2cf41d6c185075b2cdc1d6c0e5075b15b41d6c851075b2d141d6c805075b2c6c1d6c4c5075b0ed41d6c4b1075b118c1d6c4c3075b1be41d6c547027f070409fcbc5027f2cac09fc063027f0cfc09fcb33027f1b4c09fc445027f10fc09fc41d027f106409fc3ad027f103409fc1db027f079409fc13f02d11b4e5e286d396561b4e03186d38f5e1b4e0e086d3965e1b4e59f86d38c3e1b4e5a286d3898e1b4e40286d387f21b4e10d86d386961b4e369873b8a5e1cee46c873b839e1cee1ee873b8da21cee555873b90c61cee1db873b92961cea2a3cb2f0a8f06142a3c4c30a8f2cfc2a3c61f0a8f2d142a3c7710a8f2cf42a3c0290a8f00342a3c6f90a8f131c2a3cb350a8f15b42a3c2290a8f1a1c2a3c6d50a8f09fc2a3c54710a72ccc429c5ed10a706142dd45ed966a17b61fc85ed87d617b610d85ec8a8f2cd42a3c56d0a8f0c542a3c5470e8121460c2885187ee16ea423c185108f1074222433f89b6082216cc43905b30cfc15f42cd85c60b3616c82cd8d4a078a07bcb3501ef2d1407bc80501ef0b3407bc21b01ef0d2c07bc0f70d810d66386835987fe0d667608359967a0d6671b835980220d6659a8359909e0d6600983598a9a0d662c483599c0a0d6630e83598aee0d66666835981ca0d6659983599c1e0d660f5835982020d66303835989920d660f183598c320d666c2835985b20d6631283599b360d6617183598a1e0d662a583599ada0d6638183598b260d666c083599c020d6615b83598c060d6631083598c260d662d683598c460d66294835984320d6675b835986b2211e4b0884787ba211e002893c8d8f262c363c6c7024918ae3158504905b08d421c4829968a20a624888fa90171bdc405c6fd06591ff649c8b348f972cdc3e5c6fd0f972c843fe45478456151a3dbc5630f6f0974250427d966a09f613e82f28f670034343403980ba00e20fcc39303f30d0c0fcc08b03f307e42c8427d84fa07423d0cb490f4312f43d0c4b10c611e1e1788787808a11e23c1cb0110d51e0659784c48d432cd4350c4e50d41133626687818d7a1e0657b889a8eef2bd44354771830a06023a4c1d90e930d2c47040298e3a00a23a0c4bd0e832d243a0c06f0e8314f40cc471184661c46766871184460eae77383aa8037006c59544ff966613fe27f81d2875707d41d5470b97d61b3a383c4fb0b7d1a8617986a1808a0bc234ec03b0d3b00fc17a46298c52169a0d3c583034f069c46b4323864615ba016c613005b00b434ac6230a510ff659e83fd9d820ff60c483fc86b32cf41accec106b322bc1ac413d99ce04f609e8ce487fb3b2c1fe4659883a241a328c5450b6119366c7864d8ee2363231bc53108f518c60cc86318a5a075a306c6210b5917c65d085be87eb081c1facb5d08bd0da659a836984fe0bca19fc513055d0886110833f87ea231215bc33f056d088e111890085c70da41714387867e1c2a016c33f005b00b41c341cb867e072e1b481ca83e30da40f840a986d202a211ac3690469002e111800a8bbb088c2f845c1805a18c210ac33f042b0da410a4233844608ca2d9c02d0e0d15de111860c85630da4158c33f05610abe19f82ae802300442bbc33f0aed10de19f84378022))) (q (q (ReplayFast.packedGroup 6 0x1536112854d90ca15361d4854d8a9a17c65a485f1896217c626185f180de17c626d85f1967e17c610885f188fe17c610085f180d617c639b85f18a1a17c659e85f1818617c645e873a8bc32cc42f0c0db0bc316842f0c1830bc30cec2f0cb470bc30d3c2f0c4c70bc317842f8cb330be31ffc2f8c5590be313142f8c4c30be32cbc2f8cb3f0be307fc2f8c99b0e6d178659885e1968e178606d85e18ec218ca2d0cb310b43036c2d0cb470b4317842d0c33b0b4325b42d0c6f70b432cf42d0c4a50b4301ac2d0cb330b431d842d0c4950b43168403745e18bc217c659985f1894a1bd22f0cb310bc3036c2f0cb470bc31d842f0c5f10bc307042f0c1c30bc306ec2f0cb2b0bc32cbc2f0c4c70bc301bc2f0c4b10bc3130c2f0c1e90bc32cfc2f0c08b0bc3186c2f0c06b0bc31cdc2f0c2df0bc32cf42f0cbf10bc3227c2f0473b965e1cee36a873b8d520e3a2f0ca150bc118de05a866a8c6718dc03745f1966217c65a385f181b617c61a785f18a4217c63b085f1896217c60eb85f189b617c623f820684672ccc119c0f30e75088e11982228bdf2cc42f7c1b3107d170637e85c190121b9226ccb3309b313642e0c3e70b8313842e0c5e90b83136c2e0c33f0b8309b42e0c10b0459087610e85c1914e0e3a0d1cb3d034728340d145b38eba1b9a2d6cb310b5b06cc2d6c2650b4f00fc103432386462d222d1cd970b4713cc2d1c81f0b471f44416459383060cda2c4c09d070115360c188d48747060c29442ff96920bfe1f382ff8be20e8a13bc62904ef09dc17f452986020cda201c5c10805143e2d9863285ff0bfc2d342bb8b460aea009c0130a9914162d1854c820b04146c344c9820a3612126c4c91b0908d611a824c842b08542d644e98bde16b2183c30709d10c161828504843f087c2874217842e14a215dc2bb0b1115362a6858885730ae42c9454b8a96164a2a7c54f166d115e37c845685b70b6c59945458a8a2cc2025c04b1669028e42180a28efb2f8c3d641df83be2d1206ac0d51661056609b815883ab07545974197963e065a1e8c3d1166114262848b3087870f0c59b44a5894a2cda3bcc50916610e361c68b308e47254c59846e392f22d12369c96d12ed0e5e37c8396875b0eb459946ad92562d2233cc32112f5155e37c855685071be4141429f8df20a7a33ac3bd101d11262248b308ce33d44338c40f1ea518be1fc81248b633b3c2d8c2191d850ad615a85b0849f2cc4127c4f1049d18b65a4862d954618b639188a286df0dbc5984625847e189627885c28ba3103c22245cf8c5a13a22cdc6250a1d0eae76383aa8843174459542e596660b9626d82e5908a075a013c421004f009c17244979692125e57a84979692125e42684968a8f1fec2cd40a59af2029666680a59b4e029659780a59666029670780a5820202960f5854681470714051c1b3014713c4051cb3301470c84051c0a501470bd4051c77901450f460d983d184e609920fac62f03eb07d41e8c3d11dc911362e78b2a85e72ccc179c2f505e70bcc226c0a10899188e0e086238c2a0892310c7dd1689151606d85458386151603185458412151633c840888732cbc21cc6d108732f04371442f932210be4cb81d28347068c59e436f83760d3a171c01305c71534171c58905c73814171c01105c7181c171c2eb05c715dc171c4c905c71c34171c42f05c70b8c1b7cd6d06df361c1b7cd9b06df152c1b7c59306df38041b7c60306df184c1b7c62306df14a41b7cebb06df189c1b7cd8106df365c1b7c54506df16c41b7cdfd06df17dc1b7c2d306df18841b7c5ad06df3adc1b7c31106df3b441b7c71106df084c1b7c2bf06df0abc1b7c51306df10e41b7c23506df078c1b7ccb306df32d41b7c67106df19d43be426782c61ae2061c1510187030c133c36f04cf2a8413342d9846a0b622ebcd650baf253c6b145d5885e0b8a253c5d7094f175436a43fb968a0fee50783fa834724740d1c4a70347068c32fc6690cbf2ef432f40a38f4a028e05184da8d532854410463783d2005a2bec0930bd10c6e5a2831b8ffe0c6a2a7cb310a9f0a6c2a7c4f10dc9151e59e85479c6e151e26485479b0a151e2d18547966a151e42785479b36151e15d85478b12151e70285478c0e151e30c85478c4a151e2878547884e151e217854785c6151e6b685479b02151e6cb85478572151e2c985479c02151e30185478c26151e31185478a52151e10c85478022151e30585478aee151e76085478e06151e15b85478c42151e2d685479d6e151e38885479d96151e10985479dce151e15f854783ea151e15785478a26151e21c8547846a151e0f1854799ce151e67285478d5a151e35483fc86df2d241b7c0c306dd14ce00287d685b72cd416dc31505b711e416dc2db0a67050c3fb44a58ffe248a200c2d308033604200c5f70803365c200c6511bf904fe659813f996a04fe081813e837b018c0de43f588022d121f7cb3707df210c1f7c7f90dc908ae11581d6875b0b141d6cb9d058d0d66031835987ea0d6615e812886372a8c00c41f980c607e2161cb4505870b0c18dc4a509c903c659f80f18c8e03c2161c3e505870fbc272427d8eda0c6209fccb3027f32d409fc807027f22cc2be404d830a0132087c07f021d03de59a80f7862a09f2026cb47009b1314026cb37009b03dc026cb27009b) (ReplayFast.packedGroup 6 0x27e0c1809f9282027e172809f8236027e59a809f91aa027e598809f968e027e0a9809f85ca027e074809f9656027e17b809f967e027e30d809f84c6027e04f832790020c9e4b8832782360c9e193833b96920cee551833b828e0cee421833b81b60cee1a7833b85360cee0e0833b838a0cee11f833b8c4a0cee276833b8cfa0cee258833b83c20cee2868200864f0e8c59a42fb8c460fc217bc15305ef0dbc59742e582360b9659a82e584c60b9604f82e5968e0b963e582e596920b962b682e582a60ed2170c0930b71054e08d8153966a054e1318153813e054e40081539662054e5a381538df2054e28c81538a42054e27181538b96054e5a481538ada054e17081538602054e19b81538332054e3c3815382a60f42170cb3105c32d1c170c26305c3027c170c80105c3046c170c6f905c31464170c4e305c3172c170cb3505c32d24170c2e105cb15b4172c52305cb2cdc172c6e505cb2d24172cb3105cb0c84172c91f05cb0d2427742e18dee0b8637e845482370b8408dcb3102372d1c08dc2e50237131c08dc11b05ef03a417bcb2b05ef250417bcb3f05ef186c17bc34f05ef070417bc1b305ef071417bc4b105ef0b7c17bc06f05ef227c17bc47f05ef0bcc17bc64113350bce59f82f3875e0bce5f882f38a160bce39b838085cb098c172c09f05cb2004172c2e105cb202c172c1210be5046e131811b813e046e400811b924a046e0c1811b813e046e598811b968e046e28c811b84c6046e37c811b8b96046e400811b89c6046e4b8811b8ab2046e170811b9016046e196811b8242046e172811b8366046e2d6811b823607fa172cb4905cb1484172c3e705cb1634172c50b05cb10d42df42e1965e0b865a384c482431e3c44341138376044e0e38b2e81db3d84076c27705ed027e04f80ed966e03b60c1832c8187186c061c3b10db9027e599809f84c6027e5a3809f9662027e404809f81da027e04f80c3966a030e2ba80c38ae6030e06181138366044e0e2811382260486190812185f61702089cb330227136c089cb31022709ac089c2e50227096c089c3830227138c089c6f912b9030e2248b32813f2ccc04fc263013f1bf404fc809013f2cc404fc121013f06ec04fcb2f013f044c04fc731013f2d2404fc321013f131c04fcb47013f03b404fc2e1013f070c04fcb2b013f071404fc1b3013f070404fc341013f185404fc941013f0b7c04fcb3f013f027c061c89f01871e7c061c08b01871494061c0c30e6d044e13181138dfa044e40481139662044e0908113968e044e07681138b1a044e0e281138366044e599811381b6044e2c981138b82044e2a781138e52044e5a481138bd2044e26d81138116044e29e81138226114a090c34f0243098c090c80902432cc4090cb33024325c4090cb4702431484090c55902430b24090c4db040d03b659880ed966603b619380ed966a03b613580ed85e603b6076812085e72cc4179cb4705e7148c090cb3302432cc4090c32702432cd4090c26b02430484179c26305e70bcc19dc32106770bec2e04327876a0c9e598832782420c9e0dd8327965e0c9e131832790120c9e0e28327968e0c9e28c83278df20c9e4b88327833e0c9e0e1832796560c9e0d9832783820c9e59983278c2a0c9e26383278e760c9e59e832780d60c9e164808a82432ccc090c121064f112459a4121869e0486599812184c604864048121966204865a381218a32048637c812189c604864b881218ab2048629081218dfa0486204812183fe0486103812182420c9e26d832785460c9e4cf8327907a043a131c18504c5022e26d808a85e72cc4179c1c505e5098e131832c85ab073428842639662098e06d82638676098e2a68263966a098e5a3826384c60b5619b82d58a520b5646a82d596920b5659982d587ae0b5619382d585aa0ed21ebc6f907af146419e42639662098e06d82638676098e5a382638a9a098e59a826387a2098e1eb82638376098e0e28263965e098e258826380de098e261826388fe098e2d082639666098e3ff826384c6178619385e1876a178616a85e1893a178637a899e84c701bc131c6f904c71464131c58d04c70cf4131c39d04c72d24131c2630bc31b9437a45a1967e168626385a189b6168610085a18e6e266a284c4e510350f5e59883d781b60f5e19d83d7968e0f5e2a683d7966a0f5e1e883d787ae14261a785098a12168637c85a18a42168659985a18ffe168619e85a1873a16865a485a186b616862b685a18332168619085a18dca1bd22a6c54d0b432cdc2d0c18306591536598854d81b615365a3854d8b4215360c1854d867615362f0854d838215360e1854d837615360d9854d838a1536595854d965e153630a854d8a9a17c659985f18ffe17c641b85f18be218ce2638633896218ce261863380de18ce16f8633967e18ce23f8633913e18ce319875d8df21d760c6875d864e1d7611f875d8eba1e9640a87a595861e9659e87a592961e9646f884a8ebb2cfc3aec2570ebb2d243aec2950ebb0ebc3aec641133518ce5988633898e18ce3548633863a2cf22f8cb310be306ec2f8cb2f0be3070c2f8cb2b0be318542f8c1c10be31e3c2f8c4c704491536598854d968e15362f0854d83761536597854d8b4215360c1854d83861536595854d8c2a15360e2854d836615360e0854d898e)) (q (ReplayFast.packedGroup 6 0x4de09d867482432ccc090c2850243148c090c1b302430714090cb49024312c4090c4db0243022c090c22d024308cc090c11112e5008e1a780239662008e06d8023830a008a06ec7210cc9008e196802380c2008e01180dd83022cf2011cb4700472cc4011c5210047008c06ecb4901bb0f5c06ecb3301bb12c400b4023968e008e59880238a46008e290802384ca008e09080239636008e25880238046037613a80dd87a2037627780dd83ae037617f80dd88fe2512011cb3100472d1c011c06100470c8c011c40900470c9c011c0dd00470484011c4b100472c6c011c265004708fc011c51900471484011c6f900472cd4011c01700472ccc011c21b004720dc011c1970047000c011c023026f09e409bc169026f075c09bc47f026f07b409bc199026f285409bc291026f065409bc13709fd066659881998a4206660eb819988fe066628c81998df20666331819986b6066614581998b1a0662145c41d05171064145c8d30517081c145c765051707945954195966a06561c781958522065637381958d8206562618195832a2cfa0f6c4b103db075c0f6c44303db07b4145c09b040d07b62c68706832f2cd40cbcb47032f2cc40cbc521032f10240cbc121032f12c40cbc017032f2ccc0cbc837032f09940cbc23f032f065c0f6c49303db2b140f6c94b040d065e0308197968e065e59881978646065e2048197864e065e291819789de065e1e58197967e065e22181978732065e1d7819786fe065e59a81978a42065e09081979636065e2588197802e065e5998197906e065e28c81978df2065e10d819784ca065e11f81978cc6065e3b2819786b6065e59581978e0e065e1a0819784c2065e14581978dde065e34f819782f6065e52381979122065e40b819785ca065e32d81978d9e065e0368197866e065e186819783ca0822090cb3102432d1c090c26502431024090c5190243148c090c52102431be4090c39d02430d6c090c121032f09d40cbc779032f0f440cbc4ef032f2ccc0cbc3d705fd048637c8121966204865a381218a3204862048121873a04861ad81218b7a048650a8121833e04861328121847e04861918121832e048609081ed966607b61b7842882432cc4090c23f0243148c090c52102431d84090c26f02430f9c090c4ef0241065e583878282431264090c2610d59037659880dd8a32037629180dd8df2037659280dd81ba048659e812183da048609081979692065e1eb81979666065e3bc8197966a065e0cb86ee82430dfc090c4130243102c090cb3102430994090c535024309d4090c6ef02432ccc090c12116690c9e5988327968e0c9e29183278a420c9e030832784ca0c9e19383a396360e8e5a483a389620e8e1d1843584ea10d61e8843592de10d6277843583ae10d62808435928a0bfa1d1cb3107472d1c1d1c519074710241d1c31d07472cf41d1c6f9074714841d1c0dd07470c9c1d1cb1b07470e8c21acb33086b12c421ac265086b08fc21acb35086b20dc21ac43508930d6c224c6630893252c224c493040d10d65a3843580c210d65a48435896210d621a844980b611262b5844988161126383896e886b2cc421acb47086b148421ac523086b018421acb49086b08a421ac265086b074421ac279086b1a9c21ac3e7086b163421ac93105290e8e2588016864f1be4193cb31064f2d1c193c519064f1024193c31d064f2cf4193c265064f08fc193c523064f1484193c323064f16f4193c39d064f067c193ca15064f0d6c193c3a3064f2ccc193c3d7064f0dbc193cb49064f10a4193c275064f0f441934429966a10a61c78429906e10a637384298d8210a634d8429848e10a60ac842989862cfa1d1cb3107470c741d1cb3d074710241d1cb47074716f41d1ca15074714641d1c6f90747067c1d1c39d074709941d1c23f0747148c1d1c323074711241d1c761074709bc1d1c545074717341d1cb35074719d41d1cb2b07470e3c1d1c3a308532d24214c4f108532a84214c6e708531b04214c24708531b143f643a38a060e8a06ecb2501b910262608409966210265a384098ffe1026599840981b6102659884098a421026258801687472cc41d1cb4707470c8c1d1c061074718541d1cb35074709bc1d1c23f074714641d1c523074714841d1c6f9074715ac1d1c96f074713bc1d1c3e707470ebc1d1c39f07471ab41d1cb3f074713c41d1c6210747131c1d1c71f07471cec1d1ca1507471ddc1d84323965e0c8e5a384c486270c8c18943838ade0c4a110c6ff062503b62fc80ed860a03b631c80ed9ec603b6076822086df149c2ce4349839e1d6219dc3eb081d0c9e27782fe828b03140a240178ec2005e26d8017802e075a172c73d05cb1d5c172c38f05cb1d6c3a542639b360aea082cd6d0209027e23e8b4480c3027c030c06104c72d24131cb2104c72cdc131c1830659035653080d58e6a03562148a6280c32cc4030cb4700c30b94030c32700c32d14030c4b100c31244030c06101ab158c06ac2f701ab0354131c52d04c7098c19dc5e90b4d0c9e04f8327964e0c9e59b832783060cb217bc56b07690b9659882e5968e0b9604f82e58a320b965a282e5964e17ca02fc19900bf017c350409f9662027e5a3809f813e0b965a282e58a3220a2131c52d00dd054e2b585be82372cdc08dc6f50dc9027e2f9809f85ca) (ReplayFast.packedGroup 6 0xb6647482d885ff24dc09342fb83820bee38d82fb8b6a18fa16bcb2b05af1c6c16b42e58c1a0b966b6840085af186c24642ad82220eb212cc5eb04b30964103429b8f260a6e38c857084b32cbc12cc4cf04b10a463fc82ac8517137c5994271863e09c603284f6849f026421f42198dea27520f6c65f1679046e41b811a832b1e443424181955606063ca81d281e303c45954145967e051630d87cc81d32d24074c3ff01d315b4074c71101d1008e0118145968a05162488145828a060601188fa828b008c0a2cb45028b2cc40a2c519168d03a67e7831281b70dcc06dc4b30af901c659e8071843201c60fa80719d8201c675b8071862201c676580718eea01c677383fc80c32d14030c3df00c311ec030c0710889008e0c28023832a008e0c0802380c2008e01180db87f2036e59880db887e036e44080db85ae036e29380db875e036e1d380db967e036e59e80db8c3e036e06d80e981d205161a7814596560516092814583820516449814580da05162638144832b2d1c0cacb2f098906065a381818b1a06061d28181876a06060c28181830206565a48195963606565988195968e065628c81958a46065629081958df20656011819580c206561fc8195887e0656440819585ae06561d38195967e065659e819581b606564ad8195863606565998195824a06564078195800a065659881959242065659581958fae065649681958382065600b84b0830306140c0c023030301840c0cb47030305340c0cb310303148c0c0c4ef0303000c0c0c3f9030310fc0c0c88103030b5c0c0c3a703032cf40c0c37903032cfc0c0c43f03030ebc0c0cb3103030d1c0c0c99503032cac0c0c4c706f5050e58d831a82772cbc26241358b52110a07ec941167d03ee5a480fb966a03ee09080fb862a1a8206ac4c701ab130c06ac73f167d008e26080239662008e01180d58386035659580d5836603560e280d5837603560e080d5864603565a380d581aa03ee58d80fb964a03ee5a480fb87ce03ee4a080fb967e03ee30d80fb828603ee02880fb832e03ee59e80fb81b603ee0c2819481ab061406ac32301ab04ec06ac78f01ab1e2c06acb3101ab2d1c06ac02301ab060406acb4901ab03f406ac1c301ab2cac06ac1b301ab071406ac1bb01ab070406ac0db01ab185406ac24f01ab0a6c06ac23f01ab0ed406ac94101ab131c06ac4b101ab01bc06ac34101ab2cfc06ac6d501ab084406ac1ed01ab2ccc06ac7ff01ab2a8c06ac47501ab1e8c06ac5c301ab0c2c06ac39101ab1a4406ac1b701ab04d406ac0af01ab03ec06a41ed966207b601181ed838607b659581ed81fa07b606d81ed853607b619181ed8c2a07b60d981ed838a07b60e081ed811607b613881ed8a1a1b020ccc8bd072104ee07e813b966204ee011813b838604ee595813b837604ee191813b82762cc20c0cb310303008c0c0c1b3030307140c0c32303032d1c0c0c18103331e3c0ccc3e7033301440cccb3d0333065c0ccc0db032b06540cccb3303332cc40ccc0fd03332d1c0ccc29b033308fc0ccc3230333008c0ccc1c303332cac0ccc61503330e7c0cccb3f0333224c0ccc3af03330ed40ccc4c703330d040ccc49d033315b40ccc64103330f8c3624195966206565a381958646065601181958386065659581958c2a065607e8195853606560d9819583820656375819584de065659a8195832a06663b28199942a0b7a0cbc4b10529065607e8195966206560118195836606560e0819580c206565a381958e9e06561d78195873e065659f819592fa065616f8195877e065650a871e830303f40c0cb310303008c0c0c1c303032cac0c0c1bb03030c8c09dc0db02770bec26340fd898203f60c280fc82432d24090c56d02430c543a040fd966203f601180fd968e03f637c80fd838603f659580fd836603f60e280fd837603f60e080fd864603f630a80fd824203f65f380fd963603f659280fd969203f61f380fd896203f62f480fd842203f623f80fd828603f643180fd827603f602880fd898603f628580fd967a03f659f80fd875e03f626380fd912603f62c080fd8daa03f635480fd8c8203f60e780fd83b203f60b580fd81f603f641580fd81fa06060a880c08287089426341218242050e5a381438646050e2618143967e050e01181438302050e59e8142830301840c041439662050e0e181439656050e30a81438382050e246864882771be409dcb4902770f9c09dc0510277163409dcb3d0277131c09dc74102771cec09bc315166904865988121968e048619181218046048614681218386048659581218c2a048614281218a32048629181218df204860d98121838a04860dd8121838204860308121863a048659e8121824204de2de8137833e04de50a8137826e04ee1eb813b969204ee263813b8b1a04ee16f813b845204ee36a813b8a122cd209bcb47026f2cc409bc31d026f2cf409bc285026f0a3409bc523026f1be409bc1c3026f2cac09bc1c5026f06ec09bc1c1026f2ccc09bc1370b19048637c8121966204865a381218a3204860308121863a048659e8121804604861428121851a04862918121838604865958121838a04860dd81218382048619181218ffe04865998121824204ee310813b8b1a04de30a8137898e04de35481378daa04de39d8137903604de59a81378286))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1625e82c596920b160c282c590c20b1616282db811e0b6e04582db8a020b6e10582db887e0b6e22182db867615e2162cb3f058b14343654283968e0a0e2588283897a0a0e0118283900a0a0e0e082838e360a0e0a7828396560a0e3d8828380c60a0e19f828396660a0e551828390860a0e4a58283840a0a0e20682838da6051a125c3b904970894125cb3304970704125c71b049716d419f414f900a053e38d814f85f6053e595814f8286053e00c814f9666053e54f814f83f2053e004834a82632d1c098cb2f0989017e011805f80c2017e402805f830a017e02f81318262053e2ac814f87f2053e21f85008263017c098c18502630a0c098c501087d017e5a3805f8046017e030805f900a017e0c2805f88b2017e098805f80be053e2d7814f883a16ea01cc03909c903de12580f78972150a02fc02300bf018402fc80500bf116402fc13100bf1be402fc18500bf0fe402fc3f700bf0fac02fc3f300bf155402fc48b00bf067c02fc39d00bf2cf402fca1500bf285c02fc0f700bf115402fc54700bf118c02fc98100bf10b402fc14f00bf234c02f414f8046053e030814f900a053e5a3814f894a053e20486ca81ef008c07bc80501ef2d1c07bc18501ef08a407bcb3301ef131c07bc58d01ef131407bc4c301ef2cfc07bc61f01ef053c07bcb3501ef03ec07bc0f7058b0b6c162caa1058b0014162c27f058b0f7421a414f871e23ca098c02302631164098cb4702630614098c22902630184098c80502630ed4098c2f7026315b4098c4c702630334098cb3502630a0c098c445026310fc098c5a50263167c098c3af02632504098cb3f0263187c098c131029f12940a7c3c3029f1bbc0a7c311029f09f40a7c051029f04940a7c24f029f1cf40a7c429029f2cf40a7c75b029f03c438f4131968e04c64a081318ace04c61d78131876a04c62b68131966a04c62b4813185ee04c60c28131804604c6599813186fe04c62638131967e04c630f81318262053e028814e826304c41124283968e0a0e1da82838ada0a0e59a828385ee0a0e2b4828386820a0e011828380c20a0e402828387d60a0e1de828388aa0a0e599828381fe0a0e25e828385020a0e26d82838a7a0a0e1168283858a0a0e22982838f3a0a0e398828387c61aea11cc239050714ac1414459965e140a22acb4708ab018422ac02308ab0d0422ac56d08ab0f6c22acb3508ab1aec252428196660a06079828087af2d1c258428196660a060eb828189b60a021a9cb4706a7018c1a9c39300dd043e087835389120cfa0b5c3eb02d72d240b5cb4702d70ef40b5c4ef02d715ac1eb414f898e053e597814f8b5e053e59e814f967e053e402814f83f2053e047814f9656053e036814f828a053e2c0814f8c36053e449814f8bc6053e0a7816b82d60d4e227835391e60d4e062835382120d4e3ad859882630704098c71b02632cac098c063026304c41a9c20306a703fc1a9c4db06a70d4c4b5436980da0da6346812485ff2cd417fc3fb1341018603082ff89222d12030c36900c30614030cb4700c32d14030c3f700c3008c030c06105ff200c17fc7f905ff2ccc17fc4d505ff263417fcb4905ff2cac17fcb1f05ff013417fc4c505ff130c17fc77105ff0bfc22acb2f08ab2cfc22acb3d08ab01b422ac2fb08ab187c22c406186d2018622a8061968e01865a28061830a01861fb8061888a0186011806191f6018628b80618a2a01862c680618a920186030846d88da12665ec8499809a1266262847d86321072236c41908db1b3c236cb4908db0c84236c8c908db13bc236c52d08db1a84236c46d09b90da65a2836989220da6011836988fa0da65978369968e0da65a28369830a0da61fb836986d2126640184998ff212665998499931a126659584998e36126630a8499859212662618499811e126659f84998a1a16ea1b4c02306d311f41b4cb2f06d311541b4cb4706d32d141b4c18506d31b941b4c32106d323ec1b4c54906d30bec1b4c06106d3145c1b4c58d06d323241b4c369094111f62628b4688ab131c22acb4708ab2d1422ac02308ab131422ac4c308ab2cbc22acb3f08ab115423ec86d08fb0bec09e4455804611565a38455898a11565978455830a11565a2845587ee115621f84558a02115617d845591f6115623486ca837f14dc0df4449824e11264608124886b1be421ac00d0d09023e0ff808f8402023e04784da88530a44214c791085301943ea441d8df2107600683c685030a0411644198e160c7a044c3410111102637c8409801a0652200cabf0b050ff60c588d487bf2d241efc48309990f5e4bf86ac87470c841d1c3010d9d0dfe5a384c486b312441ac422b846208aa1b9c75b0e3d0dbe3ca836f8c8e15c21a7c78700dd00c60188206837f06fc38943498a160d26047858881e30fe4078c95b01e323bc078c98b01e10c9e26280d486470d2436a431d839e0762188c56d0e490c367af830d96920c36189830d87fe01c2185c7ef06170bec185c63f06171c9c59542d980260b6670282d98c0e0b6630c82d989920b666cd82d98a960b6670082d98c060b6630982d9843e0b6600882d98c160b6600582d98d2a0b6675d82d98c4e0b6611a82d99b020b666cb82d98ca20b666fe82d98bee0b6616982d98c1a0b6675b82d986220b6676882d98e220b6632b82d98426) (ReplayFast.packedGroup 6 0xc65a38031804600c602f8031966600c63fc803191f600c637c8031801a00c62c68031811a00c60508031863200c61f48031894200c63278031864200c642180318ffa00c63d08031807600c2050c4c5168d023602f808d96660236011808d8ff2023601c808d863e1bd202fc09f00bf131c02fc03900bf2d1c02fc02300bf017c046c08d01430284078c0f101ef2cbc07bc2c901ef130c07bc08f01ef2cfc07bc737133503c65a280f1897203c626d80f1840203c637a80f18dca03c63fc80f182d203c6156847a81432d14050cb470143017c050c08d01431634050c09f0143021c050c2c30143008c050c321014303c4050c47901430bc4050c27f014303dc050c0a10237216408dc3190941028659780a18142046e26d811b83b60d3207bc0f70237090408dc23d04b1027e5a2809f8072027e5a3809f8046027e59a809f8236027e594809f9642027e026809f9692027e262809f8986027e25e809f8962027e597809f967e027e0a8809f9666027e066809f85f6027e148809f8616027e0d9809e82a32d1c0a8c03902a3046c0a8cb2902a313140a8cb2f02a312c40a8c4bd02a32c840a8cb4902a3008c0a8c04d02a32cd40a8cb4502a314c40a8c56302a3136c0a8c1db02a310740a8c85d02a1046e59a811b8072046e011811b837e046e599811b8ff2046a0dfcb35037f03c40dfc8fb037f02340dfc1bf02a3008c0a8cb4502a32d1c0a8c4c502a32cbc0a8c4b102a3136c0a8c1db02a3130c0a8cb3f02a3131c0a8c03902a3187c0a8c22502a31b540a8c45f02a31d0c0a8c1f902a30bcc0a8c06d02a301ac0a8c73702a314340a8cb2b02a32cf40a8c15103cb26440f2c6c103cb191c0f2c47103cb224c0f2c1d303cb19840f2c15b03cb157c0f2c16303cb1bb40f941db8e36076e2da83d4837f2d1c0dfcb45037f06fc0edc78f03b72cbc0edc1690a9106fe59a81bf807206fe07881bf8d9a1bd20b4c4cf02d312e40df40f1968a03c646480f187ee11ea066c7f90811021e5a2808787ca14e203ec76900fb24241a540618922159a02fcb4500bf124447d4039968e00e60118039830a00e60308039900a00e602f8039964a00e658d8039969200e63b88039896200e61148039967a00e60268039898a00e62618039897a00e65978039967e00e630f8039805200e603e803990f200e60438039966600e601c80cd883a033628680cd85ee03361da80cd819a03c62b680f1966a03c614880f185be03c60d980908073008c01cc80500732d2401ccb470073061401cc22900731dc401ccb3d0073131401ccb2f0073130c01ccb3f0073131c01cc08700732ccc01cc4b1007312f401cc1c100731c6c01cc75700730bec01ccb2b00730c4401cc0d90073018c01cc3b500731be401cc4350073102401cc79500732cd401cc03901e303c40b4c3f902d30c640b4c5b702d305640b4c49302d306041db40f180c603c60c280f1887e03c642380f1873203c60f2840c810f2d1c043c185010f187c043c4b1010f008c043c1f9010f2cac043c2d7010f1c6c043c41d010f1434043c2f7010f033449e407d804601f6030807d80be01f658d807d969201f6592807d809a01f6263807d968e01f6262807d898601f659f807d830a01f6597807d8c3e01f63b8807d967a01f6014807d897a01f6114807d896201f6402807d844a01f6368807d838201f638d807d965601f606c807d80c601f619f807d966601f6078807d841201f64a7807d826201f659a807d8ada01f61da807d886a01f601c807d8f2e01f603e8087810e05a60b481db887e076e42381db8732076a0b4c3f70bd904c65998131871e04c6554828a807300e40b440f1968e03c603080f180be03c601180f1963603c65a480f1897a03c625880f1898603c659f80f1898a03c659780f18c3e03c626380f1844a03c60e080f18e3603c659580f180c603c619f80f1966603c640280f18df203c645e80f1876a03c62b680f1893a03c61ed80f18d9e1aea02fc02300bf018402fc80500bf2d1c02fc18500bf017c078cb4901e304c4078c77101e32cf4078c4c701e31314078c4c301e32cfc078c61f01e300a4078c28301e31b54078c24b01e32ccc078caa301e3210c078c3ef01e3059c078c91901e30c6c078c3f701e30da4078c24f01e303c4162c45f058b0494162c36d06ed03c60c280f1967e03c61fb80f191de03c601180f180c603c628680f1965603c632580f1912603c607882c58d8e0b162f182c582121d6a0b3cb4902cf2ccc0b3c84302cf2a8c0b3c80502cf2a4c0b3c8bd02cf11d40b3c39102cf12ac0b3c37102cf05bc0b3c1670a5d092e5a3824b8046092e098824b8986092e59f824b8c3e092e030824b80be092e5a4824b8ee2092e59e824b8962092e141824b83f2092e595824b84960b1616282db811e0b6e2868652858b008c162c805058b2434162c5010da5092e011824b80c2092e402824b80be092e5a4824b8262092e263824b968e092e262824b897a092e258824b830a092e261824b967e092e30f824b84960b160fc82c596560b163b882c5967a0b1614182c58daa0b1601482c58df20b1654982c5917a0b161da82c5858a0b6e37282db895e0b6e14782db966a0b6e16d833b811e0cee045833b8a020cee25a833b918610fa16dc02305b7143432942c5968e0b1626182c58962)) (q (ReplayFast.packedGroup 6 0x6c67df81b1967a06c676081b18ca206c60ec81b18f1606c638181b19bfa06c66bc81b18bee06c617381b1870e06c634a81b18c1a06c618681b1884606c64ad81b1848e06c2138c78f04e3290c138c2710f0908b65a384c483e30f5c19f40519666014600d80518ac20146402805180e601461ab8051967a014611780518c3e01465a3805180a2131a090c49111fd01465998051907601461128051965601462d780518726014623f806e80372ccc00dc01b00a30f54028c1f100a32c9c028c0510243017c090c18b0751003e262800f8986003a028c01b00a30f5c028cb4700a312f4028c0510243150c59940a587ee159a028cb3300a3006c028c051014b2cc4052c035014b2cfc052c1c1014b1644052cb2b014b194c052c92d011d01465998051803601461ea805183e201465928051964e014602880a5806a029659f80a58382029667f80a587fe02967af80a59fa202965a380a5963602960e180a5837602960d980a59656029659780a591fe02967df80a58626029611680a5842a029603580a5925a029609080a58ca602961a680a59bea02963c580a58f1a029643e80a59ce20292116c4b1168d08560d98215838a08560458b3280a30704028c1f100a300d4028cb3f00a30854028c1c300a306ec028c1c500a306cc028cb2b00a32cbc028c3e700a31924028c61500a30964028c3d700a31234028cb3500a317a4028cb3d00a3113c028c21100a301441b642159666085600d821587aa08560f88215964a085601a8215967e08560e08215968e08565f38215966208563258215896208561e38215925a0856569821595aa08561a482158eca08562c88b2a83e3238c59941b1872a1b6200dc01b036312445a2401b9666006e00d81b1966e06c6184833480372ccc00dcb27003700d400dcb3f0037006c0d8c0390363060c1d44035968e130a00dcb470037006c01acb2f0989006e244801b9666006e58d801b964a006e593801b88fe006e140801b892a006e1c1801b9fa2006e248801b9f7e006e28e801b845a006e598801b9be6006e59e801b9ebe006e014801b803600d601a81b1999a06c66bc81b0806b2cc401acb3d006b192c01ac2d7006b018c1c9401b9662006e244801b803600d638d80358ca600d64968035810a00d619f8035872600d601a82a483630ffc0d8cb47036306c40f8cb3503e315b41da41b1966606c60f581b1849a06c667f81b1820206c621381b18baa06c66b681b19b0206c66ce81b1857606c670281b1802206c670781b18c0e06c617581b1846e06c62d181b1857206c670081b18c0606c617481b1801606c630f81b1810a06c610581b19d8206c635281b1909e06c60f881b1856206c615a81b19bfe06c615f81b18a7e06c616e81b185ce06c610f81b1842e06c638181b1811a06c60fa81b187b206c659581b18e3606c632981b1925a06c619f81b1836208566d38215889e085610a83e386ee07621ecc08507b3018c1ecc1b5067d0a061eb81d6845b2c9c116c3d9045b2ccc116c47f045b1224116c3d7045b075c116c4db045b17a4116c26d045b08b4140c28107c7042c1044281887e14020b5c28102d50f661ec83e396660f8e5a383e392fa0f8e1de83e384660f8e25884da87b32ccc1ecc1c504f50f562b28b4484f70f8413dc97d04f70ef413dc41104f50db61d8836c87870c441e1c3b70d3d0ee65a383b98ede13121dbc23f05390e6637b839983261b3a1bbcb3d06ef3b041bbc351124d0c5e1d8831786960c5e18b8b2a86db08941b6ca4707b10d5e1d3835787e610fa19dc4c506770d3459742e18dee0b8606882e086372d1418dcaab0637256c3314319888e0c665c58442818f031c18cc0d70db10b861de844085b72d1c16dc52305850b16170891e85870d5c5a342ad968e0ab624e83b481432d1c050c61f01432cfc261409f813e0282155cb4709890a0e123882284f709bc1504259968e09662b683b48497092c5a340a3907a028a125c23d04971244125c8fb04970964125c1b304971ffc125cb330497092c037406780ce2cba12cc25904f708f413dc29d04f70fdc13dc49104f720a413dc56704f71ffc13dcb3304f70aac1034259847a0966402824f892223ea125c3f7049708f4125c537049712042b3424190721b7a11ec519168d08c60e0823181ca22fa0f2c4b3167d06fe3f18b3482a3064c19b40f9864203e627780f9969203e642180f989e203e641e80f98fa603e607c8478823709b446840fb8a322d1a07bc8e901ef07ac59940f1967a03c626581ec814308c440c409f8e8e2222046cebb0b61021e59580878e2e20aa02fc039166d01360e0804d968a01362ac81fe8077008c01dc031007720143724031806200ee2488b44806300e4018cb470063008c018c09f006300c401dcb2900772c8401dcbd50077013401dc4c5007712f401dc4b100772cbc01dc03b00bf017c043c087011b2ccc046c7f9011b11f436740878046021e5a38087968a021e28b80879692021e2b68087810e023607d808d8242023618a808d8a6202360ee808d84f60236066825a80bf027c02fc03100bf00e402fcb2100bf2d1c02fcb4900bf15b41da403b968e00ee5a4803b8ada00ee5a2803b804600ee190803b90ba00ee318803b8076017e20e805f886a017e408805f8d3a076a01dc5e5169100c65a280318072) (ReplayFast.packedGroup 6 0x2e41f1c3c507c719ac1f1c1af07bf02d41efc75b0cb902e659f80b9912602e630a80b98dd202e643c80b990c202e63c580b98db202e633f80b981720f7e0ba83df81a60f7e0d783df816a0f7e1bc83df8eb602fa049c0db01272cc4049c7ef01272cac049c3ab01271e3c049c6f7012708f4049c63d0127159c049c0e501271b24049c3f101270f6c049c09307bf17a404e43db8a160f6e1d783db898e0dea1ecc23d07b3159c1eccb3f07b324b41ecc94d07b308041ecc1c507b306cc1ecc09b07b303d40eb40db8f1e036e37780db90da036e37b80db85f6036e2dd80db87b2036e11e80db928e036e2b380db81b60f6e18583db8c7a2cfa06dc5bb01b70dac06dc0db07b7254409243d98dee0f662dd83d985f60f661d583d990da0f6639183d98ace0f665a383d989860f6659f83d9845e0f664a683d984020f6601783d9813601ba07dc86d01f71bdc07dcb4501f7124407dc3f701f723ec07dc6f901f703ec1eccb3107b30bec1eac5bb078d0eae59e83ab80d60eae3c783ab892a0eae1d583d5874e0d221b7c36f16610eae3088b3c87272d141c9c23d02810df61a0837d8ada0df61ed837d966a0df635a8428866b2cdc19ac031066b2c9c01c430d900a04ea057c691015f02bc2e140a78a4a029e05385de85ef118459742ef99ce0bbe3d38ce485bb2cc416ec0d106f90b5e59a82d784d60bba166cb31059b0384166c1c3059b04bc166c2a904c90a8e59982a396620a8e02d82a381a20a8e11982a384de0a8e1df82a383ee0992140cb2b05031c5c226424f9662093e070824f80c6093e0e1824f8b9a0a6209dc13b168d08b675c822d9d6208b676783aa841b038c10642279d9a089e765822792863ac20a0c24f168904ee5a2813b905204ee28a813b8276050659881418ff2050659981418282089e113822d845a0a06100828189b612c2116cb31045b2ccc116c063045b2cac116c281045b081c116c2a3045b1c6c11642a396620a8e4b082a3925a0a8e59f84c285032cc4140c96105030704140c92d05032cfc261422d965e08b60ee853a844f12445a242038dee128a0d6c1c1125906ae1ff81ab8ce22d220b4c06302d3126c19f4141968a050624081418a6e152209dc24b1689048600d8b4881eb2d1c25840c38242030e59880c390ea030e43880c382d2030e5a280c38ffe030e40480c39666030e10180c3844e030e06180f5968e03d60c980f5866e03d646a80f5966a03d630880f5967a03d601180f587a603d611680f5967e03d61d780f581ea04ee36b813b8db604ee419813b81ca04ee351813b86f20502061c203018705a4061cb4501872024061c19301871ffc061cb3301870cdc061c12101872cc4061c877018721c4061c85f018721d4061c22701871844061cb3d01870f4c061cb3f01872f1c061c99501872674061c22d01870ebc061c0c30277111409dc3f9027704ec0a0c265028317340a0c2a302831f6438f413b823204ee0ff850081872d14061c22d01870f4c061cb3f01872d1c061c19301870ea4061cb4901872cc4061c8d501872cd4061c61101872cf4061c023018710b4061c34701872cac061c13b01871ef4061c1410187256c061caa1018726bc061c3df018706ac061c391018706b4061c0e5018722f4061c46b0187131c061c62101872094061c4c5018508b65a3822d966208b62c2822d835608b6068822d823208b6116828184120a0623182818962136a0d5cb4703572cc40d5c1ab05031484140c4b1002d09c60688534848f0d041da422d832608b62c2822d888608b603b83bc844f06ec113cb2f044f071c26342038242080e598820390e2080e10182278376089e5978227838e131a101c203044f2cbc113cb470989080e0b48203968a080e40482038ffe080e090820390ea080e43b8203968a080e59982038406089e113822d861208b60c98336844f2cc4113c7eb044f0994113c227045b1854116cb2b045b018c11642279692089e01182278ef2089e59a822784ca089e11382479656091e031822d83261732113c6db044f1f24113c425044f0074113c9a50431080e4cd8203967e0f4a0d8c2f7168d05a6090816984962cc2090c80502432d14090c4910243200c090c7f902432ccc090c80502432d14090c875024321c4090c12102d315740b4c47b02d32d1c0b4c51502d306c40b4c4c702d305a4101cb2f0407089c101c203045b2cfc116c61f045b1b5c116c7bb0449089e5978227898e089e0c1822788a2089e59582278e36089e11282278c36089e1e98b3e83632d140d8c47b0361080e29b8203898e080e0b48203896e080e41d820389b6080e0eb82039656080e0da820380c6080a0d8cb330363131c0d8c4c303632cfc0d8cbc7036305a40d8cb2f036316bc1124121900a04861fb8b44820b01ac082cb3d020b08bc082cb2f020b2d1c26240519ce2014670780519be60146427805183d6014635280518e1a01460808051999a01461668051820a014613180519c0a014630380519b3601466b680518072014667f805183c6014641680519b0601466cb80518572014670080518c06014617480518b360146008805185d601462bb80518ac201464028051878e01465498051844e01463cd8051871a01467e88051967e0146776805184e201461168051824201461ab80519b4e0146227805180a2))) (q (q (ReplayFast.packedGroup 6 0x8fc35b40a78382029e10380a783ba029e0f4806e800f00dc003c025000f1be4003c007014f0704053c1ff014f04641f8400790da001e1d5800781f6001e012800787ee001e1fc8007806e001e59880078fde001e0498007968e001e5958007967e001e44980078c2a001e37480079692001e43c80078f1e001e3c580078f1a001e0538007800e02e60c680b9948e02e635780b9954602e659980b98172033e1ed80cf86f6033e41780cf921e033e26280cf8962033e36a80cf8b16033e05d80cf80da033e19280cf969a033e05685e281732d1c05cc6c9017303d425840a790da029e1d580a7804a029e1fb80a787f2029e01b80a79662029e3f780a78126029e5a380a7967e029e59580a78c2a029e5a480a790f2029e21180a78f1e029e3c580a7814e02e636480b9933a02e649680b9853e02e610080b983fe02e654e80b9805e02e61a480b9837602e60e280b98e1e02e626380b985be02e636a80b986c202e641580b9813e02e604c8750814f0eac053c037014f2cc4053c7ef014f024c053cb47014f2cac053cb3f014f224c053c615014f1e3c053c3db014f029c05cc5e3017301b405cc58b0961029e3c780a78756029e04980a7806e029e59880a78fde029e59580a790da029e43080a781f6029e01280a787ee029e1fc80a7968e029e1ed80a7967e029e44980a78c2a029e5a480a790f2029e21180a787e6029e37480a78f16029e3c680a781b6029e05380b983b202e62e280b9921e02e634180b9816a02e609980b98cd202e655e86bc814f1fbc053cb2b014f0f6c053cb3f014f0024053ca3b014f162c053c82f014f24b4053c1cf014f1314253409389862d1a01bc03701272cfc049c4c3168d00de1d58037845e00de5a38037806e024e599809383fe024e1008093805e024e0f4806e806f1e3c01bc0fb006f21ec01bc05f006f2d1c01bc4c3006f3bb401bc86d006f0eac01bc22f006f187c01bc029006f009401bc3e1006f0fac01bc4bb006f2d2401bc879006f0fdc01bc3f9006f108c01bc6ef006f333401bccff006f3d7c01bc221006f39c401bcd79006f3e8401bc78b006f1e3401bc143006f2a8c01bc065006f2a4c01bc935006f37cc01bc1ab006f131c01bc4c5006f12c401bc4bd006f023c01bc77b006f383401bc635006f00dc049c28b01270bdc049c1e10127070410240378e1a00de2ea8037899200de59a80379c7200da012c6f7004b02e4012c5bb004b0eac012c0b9004b2d1c012c4c3004b2cfc012c22f004b187c012c0fb004b00a4012c86d004b2184012c093004b21e4012c78b004b1e34012c025014f2cac053c71b014f224c053c4ad014f029c067c0cf023b2ccc08ec1ff023b080408ec02f023b07a403740cf8986033e59f80cf9126033e37480cf9692033e0a180cf9546033e03280cf86de033e14d80cf898e033e26280cf8daa033e05980cf823a033e5a680cf839a033e48780cf83b2033e32080cf8846033e4ca8378804b0eac012c0b9004b2d1c012c4c3004b2cfc012c22f004b03ec012c029004b024c012cfbf004b0884012cfd1004b009428e40378c9a00de2eb803784c600de70280378c0e00de30c80378b3600de17180379b4e1312012c7ef004b37cc012c78f004b2d1c012c4c3004b3bb4012cb3f004b21b4012c87b004b017c012c0fb004b1bbc012cccd004b33fc012cf5f004b39c4012c6f7004b35e4012cfa1004b09f4012c201004b07fc012c125004b06f4012c3c7004b00bc012c1c9004b00dc012c025019f033c09fc0e3027f369c09fca93027f0ca409fc77f027f1bec09fc7cf027f18d409fc2c1027f175409fc1af027f2ccc09fce0d027f0a4409fc13f046f38e411bc23705b106be5a381af83f212c205cc6f701732cc405cc0b9035f1b240d7c7ef035f2cac0d7c3ab035f1e3c0d7cb47035f130c0d7c3db035f10fc27d41ad81ca06b637c81ad8a4606b60a181ad803206b659981ad954206b6299880e81732cc405cc093017303ec05cc3ab01732d2405cc0b9035b1be40d6c143035b2ccc0d6cb47035b130c0d6c521035b2cfc0d6c4b101eb136c07ac54301eb06b410040db88ce036e52f85c481732cc405cc0b901b7036c07ac4c3168d036e37b80db8f1e036e3f780db9656036e1d580db87b6036e21f84fa81732cc405cc7ef01732cac05cc615017303ec05cc3ab01732d2405cc86101731bdc05cc3c5017310fc05cc39f01732cfc05cc8930173267405cc995017302e406dcaa101b72a7c06dcaa301b7074c06dcb3301b7036c07ac1c101eb1dac07ac75701eb0ec407ac4d301eb19ac07ac1b910e5036e49680db8402036e0ff80db83d2036e07a85e881731bdc05cc43f01730e7c05ccb3f01732d1c05cc99d0173080c05cc3c501731bbc05cc35701732d2405cc8790173218405cc0b901b724b406dc12501b7039c06dc247082d02e63f780b9965602e61d580b9967e02e644980b98c2a02e607d80b98dd202e643c80b990c202e60e080b98e2e02e63b580b983fe02e633580b980da02e60d780b987be0d72049c0fb012721ec049c05f01271ba4049c3ab012721e4049c86101271bdc049c3570127036c049cb3101271fbc049c23d01272cac049c56701271854049c35b012718f4049cb3f0127224c049c09301730f6405cc1c101731c5c05cc76b017317f405cc35d0173) (ReplayFast.packedGroup 6 0x2be00380af90da02be43c80af801a02be03280af921a02be3f780af84fa02be59580af8ca602be21480af85862cd2049c3bb01270c44049cb3501270e14049ca91071d001e00386f4811702d434140718c3603f2012c71b004b0d2c012cb2b004b00240fc40079692001e4368007800e00962498025804a01c6038808b9662022e04580939266024e0ce80928117001c045c6f70115029e55080a792b61aba045c43f0a0101c601280718ed601c63b48071800e01c62488071892601c607d80718dd201c61d58071969201c6436807190f201c643080718dee01c63c580718f1a01c638d8071829e01c63d88071965601c637c8071952601c6031807180e2022e599808b8b86022e551808b8d5e022e348808b815e022e1fc808b8c7a022e04580a78696029e0d280a782e2029e35e80a786f2029e33680a7825a029e07185d081172cfc045cb4901171bdc045c4d1011718b4045c52f01170f14045c4450117154c045c40f011722541064071804a01c638d8071965606ba012c007004b124c012cb49004b21b4012c6f7004b0094038cb3100e301c4045c933011716ec1e34071804a01c659880718f1e01c60038071892a01c62448071892201c607d807190f601c602f80718dde01c666680718dd201c667f80719ebe01c61d58071844201c65a480719ce201c6436807190f201c67d080718f1601c63c68071952201c649a80718ef601c631a8071968e01c6045807187f201c60a38071884601c655180718c1e01c659980719c1e01c626180719d8201c66f980719af201c61f5807187c201c625d80718e1a01c62ea8071899201c613180719c0a01c600880718c0e01c617580718aee01c66cd807183d601c66b680719b0201c6080807183c601c62d18071857201c670080718c0601c617480718b3601c63818071905a01c62898071856a01c66fe80718bee01c617380718d2a01c65988071952601c60d58071967e01c6776807180e2029e30680a7870e029e3788da68117001c045c6f7011710fc280403782e600de0bb8390804b009401bc08b006f024c01bc007006d024e5a480938f1e024e00380938912024e3bd809380ca024e6fa80938022024e24a80939d82024e24880939f7e024e07d809390f6024e02f80938dde024e66680938dd2024e67f80939ebe024e1d580938442024e738809390da024e43c80938dee024e6bc80939f42024e3c580938f1a024e1fc809387d6024e1f08093828e024e21180938976024e1ad80939546024e30780938e1a024e59980939c1e024e7e880938baa024e0f580938202024e28e80938992024e6b6809383c6024e31a809384c6024e6cd80939b02024e41680939c0a024e2d180938a26024e30380938572024e15a809385d6024e70080939bfa024e2bb80938c06024e2fb809385d2024e17380938b36024e34a80938e06024e04980a7967e029e77680a7814e02e602d80b98f9e02e603880b98c1a02e61c380b98de2369a053cb33014f0fac053c3bd014f0efc053c0ff014f09bc0fd409389862d1a045c02501170194045c6f90117001c045c4950117124c045c0fb01171bbc045c3ab01172d24045c86d011721e4045c6f70117063c045ca8f0117066c045cb47011700dc045c3f90117051c045caa101172a8c045cb330117093c045c4c301172cac045c61501171bbc045c6e901171bdc045c78b01172cfc045c08b01270efc049c00501271f5c049c1d3012712b4049c45d01271724049c90f012718dc05f408b967e022e595808b8c2a022e374808b80da022e496808b864a022e2f1808b8d92022e05a882e806f1bdc01bc43f0a01009600380258926009607d80258dde00961d580259692009643680258dee00964998025868e00965958025804a00de3548037948e00de31e8b3e804b001c012c47f004b2d1c012c025006f06cc03740258dee00961d580258dde009607d802596920096003802589260096436802592660096248802590f2009624580258286009659980258032009654f8025868e009659580258c2a009601b80258c7a00960128b3e806f0d1c01bc3bf006f0d0c01bc125006f001401bc009006f039401bc379006f0a040ec4025868e00965958025845e0096496802581ca00960d683f0800f03ec003c3ab000f2d24003c86d000f21e4003c025000f0fdc003c3e1000f00dc003cb31000f1fbc003cb2b000f024c003cb3f000f001c045c14301170064045cb4701172ccc045caa10117029c045c08b017307fc05cc119017324b405cc5330a69022e01b808b9662022e1d5808b81f6022e012808b87ee022e3f7808b800e022e5a3808b819e022e290808b90da022e5a4808b90f2022e1fc808b8846022e049808b9656022e59f808b8286022e599808b9266022e50a808b814e022e00c808b9542022e2aa808b8366022e05c808b8592022a067c025019f0eac067c86d019f2d24067c879019f0fdc067c3f9019f108c067c037019f2cc4067c7ef019f024c067cb2b019f2cfc067c0fb019f001c067cb47019f050c067cb33019f24cc067ca15019f029c067c019019f2a84067c555019f033c06dc1c501b706cc06dc0b901b7022c25840b9822202e649680b983ee02e61d680b981720b1a067cb31019f1fbc067cb2b019f07fc067c4d3019f0464067c92d019f0a6405cc6550173)) (q (ReplayFast.packedGroup 6 0xda4045c65d01170494045c61f01171ba4045c92d0117178c045c6c9011502761fc809d880a0276114841080fb1bdc03ec86d00fb1bd403ec05100fb0fe403ec63d00fb2cfc03ec6ef00fb01f404ec065013b041404ec43f013b049404ec36b02f901f637b807d8dea01f6028807d87f201f603e809d81ea027621f850080fb1bdc03ec86d00fb1bd403ec0fb00fb21ec03ec05f00fb014403ec0c900fb218403ec3f900fb18f403ecb3f00fb01f404ec22f013b256c04ec007013b101404ec6e9013b21e404ec78b013b1e3404ecb33013b036c04ec4c7013b0274063c6c9018f2654063c395018f08a4063c14b018f000c063c795018f1c6c063c1d1018f1a14063cb2b018f038c063cabf018f0d94096409d8c3e0276063809d813a094a064c2fb0221031e4ad80c786f2031e1ee80c7818e032636c80c98d0a03260648400813b2ccc04ec029013b187c04ec8d9013b229404ec09d023b061c08ec793023b1cac08ec749023b2afc348411187f2044656d83d481b71bd406dc05101b71bdc06dc3f9087d0276599809d91b202760ba809d914a02760ec809d8db20276554809d8e5e027600c809d8f6a1a4203ec6f700fb1bd403ec3571679014604e80518a02014643c805190da014604e8051828e01461ad80518dea014607d80518ab2014648680518f1e0146244805190f6014603e80518dde01463748051800e014637b80518f1a01465a38051832e01461058051810a01460ee805183f2014659580518c2a014606d805180ca014638d80518ca6014601a80518ae201463f3805184ba0146028813681b7001c06dc6f501b72d1c06dc6f701b5033e2f48342813b01f404ec007013b1e3c04ec0f5013b2cc404ec0cf013b142c04ec09d02231384088c5e90223150c088c4bd168d033e5a380cf873e033e1d780cf80fa033e07a80cf9662033e06784fa81732cac05ccb3d01732cfc05cc8930173185405cc37b017302e434140f58dee03d637a80f586ae03d659e80f581ea04461cf8111967e04465a38111845e0446258808e81eb1bdc07ac6f501eb1e3c07ac35701eb2cf407ac50b01eb027407ac08f01eb08bc07acb3f01eb130c5a3407d80fa2d1a057c0e7015f0344057c119088101f6599807d8dea01f6374807d800e01f607d807d8dee01f603e80af966202be1ab80af967a02be06d80af875e02be1cf80af967e02be30f80af822202be10580af836602be08e80af8fde02be0ff80af965602be03680af8e3e02be44980af8eb602be05780f5947603d636480f581ea15fa08ecb31023b06cc08ec6f5023b1bdc08ec007023b036c08ec39f023b2cfc08ec3af023b08a408ec357023b2cf408ec0fb023b21b408ec879023b124c08ec147023b156408ec4fd023b1c7c08ec35b023b2a8c08ec209023b00fc08ec299023b039c08ec0d1023b104408ec4ef02a5044637a81118dee0446003811180fa044606d8111873e04461d781119662044625e811187ce0446067811188fe04461eb81d6819f1bd4067cb3f019f187c067c6f7019f1e3c067c357019f2cf4067c6e9019f03ec067c78b019f1e34067c7ef019f2cac067c4c7019f1314067c893019f0f6c067c57f019f1b24067c087019f03d4067c06d019f17d4067c1ff019f1344067c1c1019f1d6c067c0cf095903d633080b5816a0d7206dc22901b72cc406dc78f01b71d3c06dc05b01b7036c07ac27901eb065c25e40db9662036e20880db81b603d60cb80f58366099206dcb3101b7148406dc1c50531033e05a81ec81731dac05ccb3d01732cac05cc8930173198405cc0b5110502be59f80af83520dca03ec6f500fb1bdc03ec07d015f0d5c59e407d8dea01f637b807d86ae01f6599807d817201f6057807d81f601f6436807d90f201f603e80cf8df2033e25880cf8986033e06780db967e036e30f80db8052036e06d80f58ed603d617d80f5869603d61ce80f5955603d607a8111886a04463648111850e0f7207acb3f01eb1e5407ac7af01eb056407ac3950b0d036e59f80db8c3e036e37c80db883a036e34380db8d92036e3c980db83b2036e51d80db8a5e036e0e780db8daa131203ecb3300fb02e403ecec100fb02bc03ec00700fb21b403ec3d700fb033c03ec0db00fb01f407ac37d0e1101f643d807d9ce201f66f9807d9af201f637a807d80be01f667f807d8dde01f6599807d848a01f62ea807d899201f607d807d8f1e01f6003807d806a01f659f807d805201f6307807d84c601f6702807d802201f6706807d8c0e01f6175807d8aee01f66cd807d9dda01f61eb807d9fa201f61ff807d9ebe01f6436807d90f201f6430807d8eda01f63b5807d8eae01f617d807d829e01f61a5807d9b4e01f67df807d862601f632b807d8a9601f6700807d897a01f6301807d8fa201f6174807d9ada01f62cd807d9b0201f6381807d805a01f671c807d8f2201f60ca807d8d6a01f6364807d80fa20d206dcb3301b703ec06dc00701b700d406dcb3f01b700a406dc0b901b70f5c06dc0cf01b7218406dc0db01eb1ec422b40db9666036e00380db90da036e1be8708819f018c067c86d019f21e4067c211019f0fec067c49b129902ee59f80bb8afe02ee1bd80bb839e02ee05d80cf872a033e3ad80cf8abe07b205cc007017321b405ccb2b01731c6c05cc6530173107405cc37d0e11) (ReplayFast.packedGroup 6 0x2a617d80a9892202a64ab80a981ea02a61fc80a9800e02a601880a9815204ce5958133826604fe599813f968e04fe23d813f8aba04fe1ac813f81ca11a2099c96d026700c4099c9570267052c099c039168d03de76080f7802203de30580f78aee03de26480f784c603de70280f78c0e03de30c80f78b3603de38180f79b3603de2a580f79c0203de30180f78c2603de34a80f7811a03de0fa80f783b203de07b813385ca0dda074c95b01d32cc4074c37901d30f7419740a9966202a632980a880272cf4009c0070027004c074c0e902672cc4099c02302670e4c099cb47026704cc09fc039027f256c09fc0e5027f1f5c09fc12d165504de01a8b3e82672d1c099cb3d026703a4099cb3102670e4c099c95b0267004c099c0e5026704cc09bcb2b026f1f5c09bc007026f008c01c4133966204ce290813380c604ce3f78133838604ce23f813384ca04ce1048133807e04ce0eb84b0825b2cc4096c1c307e103a600980e987f203a6074812d968e04865a281218922048623d81218ca604864b08121965604864a6812188be04860da8121813601ba074cb3d01d3004c074cb4701d3256c074c0f501d30394074c3f901d3001c074c65301d32cac074c98b01d30614074c3dd0073131c01cc00f0073130c01ccb3f007326541aa4013967a004e003801381f6004e4ad801392ce004e0098039966200e601c80e9815203a659580e980c603a60748121838204863b481218b5e04861048121913a04862c78121891204863428121957e0486088812183f22662088cb47096103a62b880e98b1e03a65a3800e81532cc4054c71b01531854054c58f0ae100e607a803987f200e601c80a9831602a622880a9968e02a631e80a9965602a659f80a98e3602a60a680a98c3e02a628680a9883a02a622483b480272cf4009c0f500270fe4009c1110027004c054c023015300e4054c18b00e311443f44013967a004e08880138eae004e6c780138eda004e6d38013802601c621b80718ed201c60e0807180e202a67df80a981f602a64b380a992b602a676080a981ea02a666680a9800e02a66bc80a98f1e02a63c580a98f1a02a667f80a9913a02a636b80a98dbe02a62c780a98f1202a617780a9996a02a60b680a98f4e02a659a80a99c7202a638680a983c602a61bc80a98baa02a611a80a98d3202a634980a9899202a66c080a9831202a66cd80a99b2e02a62a580a98ca202a670380a99c0602a630e80a98c1202a630c80a9801602a638080a9824202a659580a9884202a638d80a9815203a66fa80e98a2603a66fe80e9855e03a630280e98a7e03a630980e985a603a610f80e9842e03a604680e99d6a03a609680e9826603a619080e990ca03a673880e98c1a03a609b80e983d603a60e580e9842603a6074813f908604fe5a3813f80ea1eaa074cf5f01d303a43d5413783ea04de7af81379d8204de3c78137966604de4218137969204de1c1813787fe04de49381379fa21472099c6e50267064c099c8d5026714a4099c5c3169104b659a812d958e04b6431812d963604b65a3812d8b0604b65a4812d84d604b62b6812d862a11e2090c0fb0243018c090c7ef02430824090c48902430484096cac7025b218c096c12d168d048607a812187f204861a3812183260482088c0fb0223259c088c95b022303d4088c3f90223001c088c11102670474099c06302671fbc099c0e10267070c099c47f02671224099c133026f187c09bc615026f2cfc09bc041026f075c259413380c604ce0e18133841204ce07a813387f204ce1a38133832604ce3f78133891204ce088813381f604ce00381338dae04ce36f81338b1e04ce3c4813382da04ce5a38133824204ce563813390c604b6258894a82432cd4090cb4702431e9c090c7ef024311fc090c007024319e4090c6e502430484096cb33025b12741a7412183f204862b987aa822300e4088c18b02231144088c2d1022318f4088c989165501c607d807181ea01c61fc8071800e01c656d8071820a01c649f8071965601c60888071823a01c601c8071831601c6440807185a201c60388986823b2cac08ec615023b12b408ec6d7023b1b7c08ec0d3023b05b41bc4111927e04465958111847a04461fc8111800e04460e081118ed2044617d81118bfa04464a681118046044636b81118dbe04460b6811186f204461f8811181a6044608a811186ba044631e874c820b2cc4082c2fb078d03ee07d8b4481eb1a2407ac0f5020b2cf4082c975020b2d1407dc14101f708f407dc72301f70bec59840f58f1e03d61d380f580d603d624a807c81b71e3c06dc3a701b7125406dc06b00f90326404813a818f187c4a440b596360482020c041016b010c104409d8966027625f829481171e3c045c4bd032d01f61a481fe80a3102c22140078dee001e37a800780a2001e1fc800791de001e02880078dea001e07d80078dee001e3778007800e01f603e808b9662022e1ab808b967a022e5f7808b87f2022e31e808b967e022e1a3808b9656022e449808b8c3e022e374808b813a022e1b4808b8cba022e04580b58ed602d60a280b58b0202d636480b481170144045c6f5011703ec045c6f701171bbc045c007011701f4045cb3101170d5c045cb3d01172fbc045c3f9011718f4045cb3f01170d1c045cb2b0117224c045c09d0117)))) (q (q (q (ReplayFast.packedGroup 6 0x14009c00700271e2c009c78d002701ec009c0830027004c051c13f01472d1c051c78f0147142c051c4c7014701b4051c0e50147008c051cb2b0147224c051c61501470014051c00701471314051c039014712f4051c7d701470254051c1c1014706cc051c5e301471b54051c19701470944051c10901472d24051caa10147028c059c0b3028b28540a2c325028b056c0a2c55f028b212435e40a39692028e0ec80a381460b5204ac207012b099404ac095028b00fc0374133965604ce59e8133967e04ce4498133800a04ce0998660827f2cac09fc11d027f008c09fc07b027f004c09fc06d027f1e3c09fc78d027f1e2c09fc007027f001409fc393027f03d409fcb3f027f020c09fcb3d027f224c09fc3af027f1c7c09fc661027f2d1c09fca1502672cac099cb3f0267224c099c6150267001c099c78b02671e34099c4c7026712c4099c03902671314099c4bd02671904099c57f02671f5c099c6bf026722b4099c15b0267058c099c0b102670704099c3b10267150c099c4d102672ccc099c84103e502c619185e280271924009c0e500271e3c009c0f500272cf4009c39300270014009c00700270804009c1ff002700bc009cb47002701bc009c039002707bc009c1e900271f5c009cb3300271ffc009caab0027004c058c2ad01631b94058c6b90163064c33b40838c86020e32a8083967a020e4498083941e020e058808380fa020e1d780838156020e0f680839156020e45380828163190c058c65501631c7c058c3250163243c058c8ab016322c4041c3950107074c041c69708dd01ee08e807b804601ee595807b8f1e01ee07a807b967a01ee59f807b912601ee30a807b872601ee002807b800e01ee36b807b8dbe01ee041807b80f602c650780b1826602c603680b1864a02c6058835c82672cac099cb3d0267224c099c07d026707fc099c3af02670704099c1ed0267177c058c8ab0163034c1ca4083968e020e4ca8083933a020e59580838f1e020e07a8083967a020e44980838c2a020e1c98083800a020e3c580838f1a020e3908083942a020e52380838bbe020e286808381ba020e06980838162020e03e80838df2020e0e98083875e020e078808383da020e59a808382c2020e2af808382b6020e12c808381d6020e123839080f72cfc03dc11d00f7008c03dc00700f72d1c03dcb2b00f7185403dc6d700f7265403dc99d00f71b7c03dc78f00f703d403dcb3d00f7224c03dc39300f7001403dc07b01071484041c2c90107021c041c1ff0107150c041c06d01072ccc041c35d01071ffc041c0d301071d8c009407b967e01ee08e807b804601ee003807b968e01ee595807b8c2a01ee36b807b932a01ee4ce807b8dbe01ee3c7807b81ea01ee1c9807b80f6020e0418133836601ba041c11d01072d1c041c207010701bc041c03f053901ee595807b967a01ee59f807b912601ee30a807b800a01ee3c7807b80f6020e0418133810e04ce10381338a8604ce0ff8133812a04ce0f78133966604ce03681338a1604ce3ff8133855a04ce1ae8133875e04ce06981338cc204ce0e9813382c2099a043cb3f010f2cac043c615010f0704043c1bb010f1434043c07d010f0ebc043c4c7010f1b54043c08702670c742bf411d967e0476595811d8c2a04763c7811d81ea047659e811d87260476329811d968e0476014811d845e0476062811d80fa0476100811d83fe04761d7811d805e04760dd811d898e0476037811d91e6047604380cf8afe033e108831c818b0034062c30d018b0014062c491018b11fc062c489018b051c062c90d018b1ee4062c0c5019f2d24067c3d7019f17a4067c33f019f2ccc067c3fb019f0ab422b40c59546031659980c58222033a01bcb470985004e37c8013847a0e72002c00500272cfc009cb47098500160098005861a001601180058c3e001609d800597ce00165a38005966200163ff800596660016567800597a6001642c800587f2001600380058f1e001607a8005967a00164ad800592ce001601b8005818a00160e08005838600160fe8005823a0016595800581ca00163eb80058c8600160948005800a04ce141813381fe04ce59a81338a460cc2062c013018b04ec062c30d018b2cc4062c7ff018b2ccc062cbd3018b0fe4062c0c50267018c099c0e102670d1c099c1290267171c13240c58026031609d80c58f1e031600380c5861a031601180c581ea031659e80c592ce03164ad80c58c3e03165a380c58ffe031659980c59656031644980c5818a04ce063813388d604ce069813386ba04ce0368133868612c201bcb31006f008c01bc0f5006f2cf401bc967006f256c01bc61f006f1fbc01bc4c3006f2cac01bc893006f04cc01bc06d006f00dc09fc0c5027f031c09fc83908d5031601180c59662031607280c58c86031613280c585060e8201bcb2b006f224c01bc95b006f187c01bc1c1006f071401bc1b3006f047401bc0c5006f1f5c01bc395006f1b6c01bc3db006f0f9c01b413383fe04ce1008133836604ce0f4806e81eb01ac07ac49501e9004e06d801281eb0e9c03e40a9896202a6478849a80272cf4009c013015325b4054c39301532cf4054c013015325b4054cb4501530fe4054cb3101530bec054c0a901eb237407ac72301eb064c2dd40a9967a02a600980a992da02a65a280a99662) (ReplayFast.packedGroup 6 0x117c03dc02f00f7026c0374003968e000e0318003800601ee4a6807b836a01ee01b807b966201ee17d807b88be01ee1fb807b861a01ee003807b896201ee037807b83f201ee04d807b966601ee030807b80f6031623480c58dca03160c985ba81670c34059c3f7016703ec090400380c6000e01b80039662000e00180b3840202ce0ff80b3805e02ce5a380b38166031659980c583d201ba059c78f016703d4059cb3d01672d14059c063016701f4059c39f01672cfc059c02901672d1c059c61f016707fc059c201016706f4059c5af01670c34059c0050167001c059c07b01671b94059c193016707fc059c201016700bc059cb450167131c059c4b101670b7c059c08f01671b54059cb3501670cdc059c30101672d24059c1670a8d02a659880a987ba02a620a80a98272031a03dc32100f7210c03dc49d0151000e01b80039662000e1868003800a000e5a38003968a000e48680039522000e5498003828e000e1ad8003892a000e59e80038ab2000e244800388fe000e03d8003967e000e05980039692000e06280039666000e1fd80039556000e1eb800383ae000e105800383b2000e0698003932a000e1ca8003882a000e00180f18eae03c618880f18a0203c627c80f18e9e03c6195833881a72cfc069ca3b01a7187c069ca9101a72a4c069c52f01a706e4069c2590d8503161eb81f881672d14059c03701672cc4059c30d01670014059c14701672d1c059caa301672ccc059c1f9096101ee5a384c2806f01ec01bc0a3006f2cfc01b40a380c6028e3f780a3814602ce3c780b381ea02ce59e80b3872602ce5a380b380520312051c0630147070c051c20901471fbc051c493014724fc051c0e101470014051c0a301672434059c7f101670324059c26501672ccc059c5cd01670aa4059cb8b0251028e07080a38df204b203dc78f00f703d403dcb3d00f70e4c03dcb2b00f700d403dcb3f00f7047403dc02300f7004c03dc49300f7124403dc47f00f72d1c03dc0a300f717d403dc0ad00f7265403dc10700f722ec03dc07b0167034c059c0e501671f5c059c1610165034e59f80d39656034e30a80d3967a034e00280d3800e034e3c580d38f1a034e36f80d381a603c606380f182b603c60b080f181e20426084813f8d5604fe59a813f8df20b0a069cb2b01a71854069c2cb01a7034c09fc123027f12b409fc76b0b0104265a4810982c20426053810990b20e42083c035020f2cfc083cb2b020f0474083c013020f1e3c083c393020f03d4083c493020f1244083cb47020f028c083c0ad020f2654083c99d020f2cf4083c5fb020f3334083c5f5020f008c083ceed020f1854083cec1020f3d7c083c005020f001c083c78b020f1e34083ceab020f07b4083c3af020f243c083c8e5020f0c64083ced9020f041c084c0e50213039c084c0d102131b7c084c4ef02130b2c084cb490213031c084caa10213029c084c48302131aac084c8590331041e23f81078046041e59581078c2a041e00381078f16041e3c68107820e042659a81098d4a042623281098dbe04262e98109883604263de81098f1e042623f8109820e042659a8109909e042671b81099fa2042624881099f7e042624981098046042667f81099bea04260088109800a04266bc81098dc6042659981099c1e04260f58109820204261268109884e04262ea81099ada04266c081099b3a042615d81099c0a0426303810985d6042630c81099b2e04260f181098016042615c8109905a042638081099c02042628981098e0a04263018109856a042615881098c2604266fe81098a7e042615f8109843e0426169810989d2042675c8109842e042675b8109844e042675881099d9e042677381099dc2042676381098b9e042631581099dba0426314810985fa04267b181098806042618981099542042635581098df204262f7806e820f0f4403740ad8f1e02b607a80ad967a02b62fa80ad88fe02b624980ad804602b659f80ad800a02b600380ad8f1602b63c680ad8fd602b623780ad815a041e0f68107921e041e2328107966a041e1e8806e815b1e3c056c0f5015b2cf4056cb3f015b224c056c615015b22ec056c6411495028e3c780a38726028e07a80a3806a028e08e80a38026028e24980a3968e028e01180a39656028e59e80a3967e028e44980a38c2a028e00280a3800e028e3c580a38f1a028e32d80a3920a028e48780a3814602b63f580ad88de02b641980ad8dae02b632a80ad816602b60b080ad83a602b634b80ad82ea02b605681078a5e041e3b585e2816711fc059c4910167124c059c0050167051c059c6ab01671ffc059c6f901672ccc059c5ef00dd028e3c780a381ea028e59e80a39656028e01a80a3967e028e08e80a38026028e24980a38922028e23f80a3968e028e00280a3920a028e03d80a39126028e32d80a3875e028e01180a38c2a028e00380a38632028e04180a3841e028e37180a383be028e0ad80a382c2028e59980a390b2028e1c880a38d56028e04580a38816028e37c80a3882217ba041c99501072cac041c39501071f5c120407b800a01ee037807b896201ee0d9807b917a01ee3f8807b8d5601ee599807b86b601ee0ee807b84da01ee1a1807b858e01ee083826480270474009c02300272cac009c78f002703d4009cb3d00272cfc009c3930027)) (q (ReplayFast.packedGroup 6 0x4e59e8013964e004e009802781ce009e068802789de0c62009c78f002721f4009c33500272c9c009cb1b00272d24009c48900272d1c009c08b0027004c013ce0d004f0214013c7d1004f06cc013cfd1004f1244013cfbf004f0c4c013ccff004f39c4013c863004f35e4013c78b004f1e34013c02700570824015c03f00570994015c00d0121009e12680278366009e7af802780c6009e00e80279bea009e13280278022009e11f8027808e009e022802784e6009e15280279b1a009e59a80279c6e009e16080279b36009e13180278d4a009e30580278baa009e7028027804e00ae2bb802b9ada00ae303802b905a00ae6c0802b8c3200ae279802b8a2600ae2cd802b857200ae15a802b8e0600ae700802b9bfa00ae301802b8bee00ae309802b85a600ae34a802b8c1a00ae046802b9d6e00ae113802b8e2200ae116802b842600ae755802b9d5200ae15f802b915200ae45a802b855e00ae232802b8b66369a009c1b300270214009c26d00270cfc009c0130057099400ec22f026d004e08a80ae80071e3c001c0f500072cf4001c0030027130c5a34003803a000e01180038006004e0028013967e004e48880139336004e10c8013800e004e30f80138db6004e07780139662004e3c7801381ea004e05180139656004e009802b817200ae0568b46803b000c00ec005003b0c3400ec02b003b20a400ecb47003b0ed400ec01d0067124c019c49100671254019c90d00672cf4019ca91006700cc01bc257006f0bfc01bc3bb169100ce5a38033800600ce0038033861a00ce0158033803a00ce12a8033928200ce59f8033800a00ce2498033892a00ce59e80338e3e00ce23f803380de00ce1058033905200ce4868033952200ce0a3803386b600ce1da8033868200ce30f8033897a00ce2588033898e00ce1bf8033966600ce0fc803389b600ce19f8033965600ce0e08033806600de3fa80378daa00de12d8037936e00de19080378e6215e200ecb47003b1e3c00ec02b003b250400ecb3f003b187c00ec4bd003b12c400ec4c7003b0dfc00ec829003b000c00ec005003b007401bcb33006f07e401bc08f006f03d401bc5af006f0bcc01bcb2b006f01b401bcb3d006f224c01bc581006f1d4c01bc71f006f283c058401d805600765a3801d876a00763c7801d9282007659f801d8c3e0076003801d861a007625e801d89620076263801d90520076001801d800a007624e801d8dca007600e803781ea00de59e8037806e00ee4db803b8e6e00ee047803a806f1e3c01bc02b006f20a401bc03700c32504030cb3f00c3001c030c30d00c32d1c030c3b500c31274030c6e500c316bc030c4c700c303d4030cb3d00c31d4c030c18500c30cdc030c34100c30014030c24900c30c0c030c0a505fd00ee2d7803b967e00ee39b803b93aa00ee320803b89ea00ee413803b840200ee447803b82de00ee595803b83c200ee0af803b830200ee3f7803b818215c201bc30d006f000c01bc005006f2d1c01bc0370077125401dc1470077243401dcb3d007700ec030cb3f098500ee002803b800e00ee30f803b933600ee488803b8db600ee10c803b82e600ee0ae8154806f2d1c01bc003006f001c01bc4c3006f2cfc01bc293006f039401bc653006f258401bc64b006f2cac01bc03700771e3c03e402b968e00ae015803b800a00ee186803b8df200ee486803b800600ee003803b8f1e00ee261803b967e00ee149803b81ca00ee329803b92c200ee325803b965600ee03e8037887a00de21d898a80570c34015cb4700570034015c185005700ac01bc3f7006f0bec01bc7230b7500ae37c802b800a00ae186802b921a00ae5a3802b898600ae59f802b8c3e00ae164802b801a00ae001802b800e00ae5a2802b873a00ae0cf802b805600de01d8037864200de1ad8037859200de5a38037801a00de18680378df200de48c8037830a00de2d78037883a00de34380378c9600de3ed8037890a00de599803784ba00de079803789b600de23180378a3e00de147867480571e3c015cb470057130c015cb3f00570614015c30d00570074015c337005703d4015c5af00572cf4015c5ab00571df4015c02900572ccc015c3fd00570ea4015c1f900572cd4015cb4900572cac015c79900572a84015c893005710bc0d44003806e000e5988003800600ae595802b8e3600ae186802b8ca600ae1e3802b8ae200ae3c7802b8df200ae414802b80c200ae003802b952600ae1c6802b8c2a00ae002802b81ea00ae59e802b895a00ae086802b81be00ae03d802b892600ae23f802b891200ae0a3802b8a0200ae062802b814e00ae067802b8dc200ae4ca802a819f05b4067c6a3019f05dc067c173019f20c4067cb35019f017c067c3030b25029e5c580a78f1e029e07a80a7967a029e41480a7861a029e0e980a78302029e05380cf9666033e5a480cf87ae05aa062c35b018b20a4062c30d018b10fc062c585018b0cac062c6e5018b1f6c062cb33018b0974062c11109b501ee07a807b967a01ee5a3807b8e3601ee30a807b898601ee59f807b845e01ee03e807b840201ee0ff807b875e01ee017807b898e01ee262807b80de01ee06786d480c32cac030c65300c32d1c030c6f900c31c6c030c3f700c3036c030c4c300c3018403dcb3d00f72cfc03dc45b00f708bc03dc5fd00f7) (ReplayFast.packedGroup 6 0x9e00980278006009e5988027803a009e00080278912009e24a8027967a009e5a380279636009e5a4802792c2009e2618027967e009e01480278922009e249802790c6009e4378027800a009e04580278416009e0428027804e00ae55d802b8f6a00ae4a58208804f2cfc013c61f004f1914013c21b004f0c6c013c4c7004f0764013c34507b9007600e8027967e00d200ec035003b000400ec495003b2cf400ec003003b004c00ecb31003b08bc00ec86f003b0e3400ec489003b11fc00ec491003b218c00ec005003b009c00ec1c1003b1c6c00ec01d00570824015cb2b00572aa4015c21b0057253c015c7b100570d4c3484027804e00ae003802b800600ae43e802b866a00ae30f802b8dae00ae235802b82da00ae000802b892a00ae59e802b802600ae598802b845e00ae5a3802b90de00ae1c6802b891200ae249802b963600ae5a4802b964e00ae002802b8f1600ae3c6802b878e00ae2b8802b852200ae054802b957600ae06b802b8f2600ae0ec802b898a00ae455802b879a00ae482802b8daa00ae280802b816e00ae04f802b863200ae3a8802b883e00ae3aa802b8cf600ae300802b8cce00ae339802b8cde00ae2ff802b969a00ae48780ba804f3bb4013c007004f000c013c87d004f0cd4013c61f004f1b5c013c46b004f05b4013c78f004f0004013c495004f2cf4013c013004f2cc4013c22f004f35e4013c489004f21bc013c38d004f175c013c24d004f2d1c013cb1b004f3f44013c491004f3efc013c313004f3b04013cb49004f0ffc013cb27004f3d7c013cdf3004f0044013ce71004f0014013c17f004f0024013ca3b004f195c013c60f004f366c013c263004f3814013c027005738e4015c4c500571874015cda7005715dc015c54b00573804015c60900571864015c59b00571c0c015c70500570074015c3c7005715c4015c0a900571b54015cabb005722bc015c1cf00571404015ceb900570c64015cecf0057107c015cee50057173c015c50f00573d8c015c639005718ac015cee100573b2c015ceb500571a54015c6130057180c015ce0d005707e4015c7e500572cac015c45b005719ec015c8bb0afd0076000801d892a007659e801d8006007643e801d866a0076009801d96620076117801d8c3e0076437801d871a0076244801d89220076249801d90c60076003801d83820076012801d8412007600e802b929e00ae18d802b8f620592013c001004f1224013c013004f2cc4013c003004f218c013c86f004f24ec013c195004f1e44013c1c1004f2aec013c94b0411007636b801d933a0076599801d966200761ca801d913a00763ca801d8d0a007655d858280031e3c000c00300032d1c000c4c300032cfc000cb1b00032d24000c4b10003004c000cb31000321bc000c0f5000316bc000cb3d000308bc000c07d000307fc000c2010003000400ec653003b2cac00ec591003b126c00ec2ed003b2ccc00ec211003b026c00ec093003b16fc00ec42d003b10cc2dd40018f1e00060018001968e00062618001967e000643e8001866a000600980019662000607a8001967a0006117800180fa00061d78001840200060ff8001805200062d780018c3e0006258800190c600064378001800e00063c580018f1a00061e380018dae00062b8800188d6000620e8001957600065498001932a000605a8001815200063c9800180f600062f38001965600061e680018b22000624d800191e60006108800183de000605b800183b2000601580018d7200061b88001839e00060db80018ce6000633780008027000c009c87d00270cd4009c863002721bc009c0050027001c009c78f00271e2c009c78d00270e4c009c0f500272c9c009cb1b00272d1c009cb490027004c00ec4c3003b2cfc00ec01d004f0394013c0e7004f0344013c7eb004f11ac013c4ef004f0c64013c3af004f0394013cb3f004f2cf4013c7ef004f2cac013c893004f2d1c013c4b1004f131c013c4bd004f15fc013c02700672b14019ca0f00672854019c0870067081c019c1ff0067150c019c1e1006701b4019c02b0cc1009e59e80278fde009e59580279126009e05580278e3e009e0f6802783fe009e0918027851a009e232802785862cd200ec003003b21f400ec335003b004c00ec7ef003b2cac00ec615003b1e3c00ec393003b2d1c00ec4c3003b2cfc00ec4b1003b03d400ecb3d003b218c00ec86f003b001400ec007003b131c00ec4c5003b12f400ec039003b0074013c07d004f07fc013c381004f023c013c201004f0ebc013c1c1004f17a4013c215004f0f6c013c1e1004f15fc013c6d5004f0844013c1cf004f009c019c1ed006700ac019cabb00672aac019c0dd00671f5c043402b819600ae35c802b82c60e52013cac5004f1f7c3ad401d8f1e0076003801d967a007643e801d866a00765a3801d8072007625e801d967e00763f7801d96560076449801d8c2a007658d801d96920076258801d90c60076437801d80da007600e8027804e00ae0e0802b836600ae2f4802b925a00ae14a802b842200ae3eb802b875e00ae0ab802b942a04ca013c4bd004f2cfc013cb2b004f224c013c207004f0994013c095004f150c013c1e1004f08fc013c3db004f059404140138a02004e00180138f1e004e1c980139636004e5a4801387fe004e07a80139d82))) (q (q (ReplayFast.packedGroup 6 0x150c015c1c101a9005e0038017968e005e59380179636005e5998017816a005e2908017801a005e29180178962005e26d80178466005e27780178632005e01580178ad6005e0e8801781fe005e2a08017858e005e1448017850a005a015c4fb0d59009e0018027897a009e2588027869a009e26d802783820822003c027000f000c003cb47000f0d34003cb31000f009c003cb25000f2f9c003c00700571bdc015c00500572584015cb2700572e2c015c64b00570394015c1290057194c015c6450057000c015c39900570c84015c185005733fc015c193005739c4015cdf300570ffc015cfd100572d1c015cf5f00572c6c015c38300570704015c71500571c74015c7c1005735e4015c2fb005716bc015c0f5005700cc015c20900573efc015c49300571224015cb3d00572cfc015c8eb00571474015c61f005700d4015cb3300573834015c245005720dc015c02b00730c6c01cc5d5007338e401cc0e900730e5401cc4c500731b6c01ccda7007305d401cc0f7007328ec2974035857a043a003c027000f2c9c0034033873e00ce020809c800f23dc003cb3d000f000c003cb31000f2d1c003c4c7000f130c003c4c5000f12f4003c4b1000f0d34003c00f000f1b44003cb3f000f20ec003c1c1000f1c74003c2fb000f16bc003c22f000f2cac003c47f000f1404003c01b000f0824003c06f000f0c64003c74f000f0784003c043000f165c003c053000f04c4003c03d000f001c019c23904d1009e5a38027965e1312012c4050951001e5a38007966a001e2b683b4800b0094002cb47000b00d4002cb35000b001c002c0cd000b0e5c002c41d000b2ccc002c71b000b2cac002c063000b08240024007806a001e59a80078006001e0038027911a009e0138033804a00ce05a8033806600e61c68039852200e60e080398e3600e62d78039965600e6244803980c600e60f88039841200e64a78039832a00e655d828a806b000c01ac007006b1b3c01ac88d006b009c01ac193006b2c6c01acb49006b0e8c19b4033800600ce0038033911a00ce3678033804a00ce0138033806600d65a38035964a00d658d8035969200d601a8039967e00e630f8039816a00e60c980398a5200e61d4803981ea00e659a8039967a00e61dc8039806e00e63e28326806f1e4401bc7d5006f1c6c01bc34b006f2cac01bc1a7006f086c01bc063006f038401bc6810c5d00ce58d8033969200ce01a8033967e00ce5a38033892200ce56b803387ee00ce25880338ace00ce2968033820a00ce2f4830a804f2d14013c013105100965a380258046009659880258006009600380258d9e00964468025804a009e0c980278726009e47b80279636009e59e80279692009e29480278752009e1148027966a009e5998027804e00ce37c8033847a00ce2638033869a00ce2618033898a00ce0078033967e00ce3688033809200ce3b3831a804f2cc4013c1b1004f131c013c411004f044c1f84025804600961498025967e130a003c321000f001c012c193066d007624783c0803707042a840078006001e18f80078832001e5a48007800e006e31d801a800f001c00ec003003b106400ecb45003b0c7c00ec335003b2d1c00ecb49003b1be400ec01d004b0094013c685004f2034013c46b004d009641b8025966600965a38025964e009600180258a42009629180258962009626d8025846600962778025863200961cf8025967e009623580258c3e0096409802587da009626386d0803b000c00ec31f003b0cd400ecb47003b106400ecb49003b0c8400ecb35003b15b400ec4c5003b0074012cb31004b0b6c012c521004b131c012c4c3004b003c012c1c7004b1b44012cb3f004b0524012c2dd004b0bc4012c0f9004b0b14115401d800e00765a2801d8006007618f801d866a00765a3801d964e007659a801d88320076190801d886a007620e801d84fe007638a801d803a00960128033804e00ce23580338c3e00ce075803381ae00ce36b8033829200ce14b803382da00ce3d48033885600ce359803390ae00ce3588033817a2152012c435004b2d24012cb35004b15b4012c27f004b1e54012c0250067009c019c1bf08d5009e59f84c2804b083c012c413004b031c012c7e106310076001801d968e007620e801d8e360076595801d80c600761cb801d966a007620c801d969200762b6801d86420076071801d80ba007601e801d84120076478801d808601ba003c013000f000c003c007003b106400ecb49003b0c7c00ec01b003b20dc00ec2591669004e37c8013847a0412003c32102a100160ee800583d201ba001c01300072cc4001c003000b2d14002c0b3168d000e00980039662000e001800590fa001619a800590de00160028007800e00765a3801d80020076249801d8922007623f801d8912007600e80259666009605a80258df200963318025804e009620e8025886a00963b480258e36009601280338dbe00ce5958033954e00ce06b803382d200ce06381e4804f0004013c01d004f2ccc013c489004f11fc013cb47004f004c013cb31004f194c013cb2b004f05a4258401d80260076000801d803a009e23f80279662009e32980279656009e1eb80278a02009e24d802680572cfc015c61f00572cc4015c6450057086c015c31b00571d24015c3dd00570e54015ca3b050d) (ReplayFast.packedGroup 6 0x6e196801b800a1bba009c0130037010c00dc18300370cb400dc8290037013400d4013968e004e04780138046004e37c8013801a004e0108013802600be5a2802f87ee00be0c180848027004c017c183005f0cb4017c003005f164c017c243005f0134017c0950d95008637c8021811e0086030802196920086011802185f6008602980218b5e00865a28021892601b2009cb470027060c009c32d0027023c009c02300270014009c87f00270084009c013005f1074017cb45005f014c017c5af005f124c0384021905200860218021830600861968021811e0086002802190fe006e5a3801b8306006e196801b8006006e2c9801b8486006e017801b967a006e047801b898e006e030801b9692006e011801b8116006e262801b8962006e1da801b844a006e17d801b80360086211802196660086010808389ae0222021c94100872cfc021c18300870cb4021c3f900871144021cb2b012d00be047802f804600be0c1802f805e010e5a280438476010e0418012805f2d1c017c183005f164c017c243005f1254017c771005f01ac017c611005f0804017c02f0087010c04ec1e900dd010e196804380c2010e5a480439642010a047c0c3011f060c196401b8e36006e2da801a80c3023c030c30f00c3018404ec09d0147028c597409d8046027659b809d861a027619a809c81472d1c262409d966e0276001825e811f0274047cb37011f060c047c09d011f023c59b409d8b260276018809d80be0276011809d861a027604e80a380060f2204ec781168d025e5a380978046025e2638097898a025e59780978e36025e00180978c360892036c3f900d902061af80818102269a00bc017166d0256366809581862232049ca0f0127282c049c0f51679007e598801f9692007e18a801f89de007e00f80938af6024e04a8093838a024a04acb3f012b2d2404ac3cb012b136435640939662024e26980938a422d1a048c3ff01233d7c076408f80c20cca038c6f900e1022e30f80fc810f0fcc1cd408587aa2cc2041c0e50107192c40a407b8b2a2d1a038c3f9110901b62ad838880c30c24030c3010041010e02180619666018601180618ff60186030806d965e01b6001806d84be01b644681e680c32d1c2624043966e010e0c1832c80430084021c6f700872ccc021cb350087060c0304021865a008601080438006010e1bf8b2e80432504010cb3f00430084021c37f00872cbc021c4c7027900865a3802180da00860218021804201c6026807183060cb2026cb1b000300045a44043968a010e011804385f6010e59784c4804301b4010c0210087060c19640219666008601180218ff6008659a80218f22008641b802180e200860bd802182fe008604b8021892e008603d80218e360086021802185f6008613080219656008606c802180c60086010804d809a0ed203dcb2f098901c65998071804601c603d807182f201c6554807180e20a2a03dc02300f70d2c2394071838201c601180718e5a01c6104807180c601c659580718e36146a036cb3300db2cd4036cb3700db20dc036c03900db0cd4036c25f00db2d1c036c00300db2cbc2624061866a0186252803080bb3adc113404981ce0122022c76f0089005e0018016808700e402140538306014e038802280931bd41704047861a0df2022c36d165d010e00188868083050c5a2403d87f2155201dc3f90aad00c60188b3680731ffc09d403797ce04ea01ac49306e900ce6bc84c88057064c2dd40218dee00861fc80218d1e049200fcb33003f09ac3fb401781920f3a003c021003d000658d8001964e00065f38001968e000600380018002005e2638017898a005e25e80178962005e59780178006005e00b802b966a00ae161802b85b600ae006802b838e00ae16e802b89de00ae18c802b8e0e00ae280802b89f600ae103802b83fe00ae2dc802b813600ae190802b92be00ae0eb802b888a00ae08c85ac802f000400bc007002f2d1c00bc017005700341da4017964e005e5a38017800e005e0008017898a005e597801797ce005e0018017802e00ae41b802b873200ae47b802b967a00ae114802b898e00ae007802b869a00ae0e3802b8da200ae3b3802b876a00ae291802b806600ae208802a8067130c019cb3f00671014019c05100670fe4019c3af00671404019c71f03fd00ae262802b965e00ae001802b898e00ae0e3802b84ca00ae261802b967e00ae007802b8ede00ae0e8802b84f200ae037802b842200ae23f802b86da00ae3f78b2a800300ac000c0010067005c019cb4700671274019c56b0067001c019cb2700672f9c019c4c5006712f4019cb2f0067000c019c39900670354019c8f7006708a4019cb3d00671044019c1c1006715b4019cb3500671274019c56900670d04019c3c300671d14019c31700670844019c1d700670fc4019c2a1006700fc019c7c300671f14019c1db006d00ae5a3858c80032d1c000c569000315ac000c00700032c6c000c02b000316a4000c59f00030004019c5210067148c019c4db006703fc019c11b059d00065a38001802e000624e80018ad200060038001964e00065f38001800200ce2628033965e00ce0018033873200ce06a8033887e00ce0e0827a80572d1c015c56900572c9c015c31900032d1c000c4c5000312f4000c50100032cbc000c0010057)) (q (ReplayFast.packedGroup 6 0x116301804585d201162cd80458022011617580458aee011601f80459f7e011603f80458a4201162698045966a011671b8045856e01163528045909e01161c780458c2601163068045842e01160f1804580ba011604680459d76011600d80459dce011631380458a2601160fa8045855e011615f80458426011611180459dc60116183804581020102021cb3f0087266c30b40419692010659e80419d8201061a880418bba01062fc8041860a010613b804185fa0106020804391da100a020cec100832cf4020c38300831474020cb4900830c4c020c091008325b40d1403b966200ee031803b81c200ee132803b825200ee1548208802b2d1c00ac039002b0c3400ac0c9002b2cc400acb2f002b000c00ac1c7002b00dc00ac13b002b00ec00ac6f5002b0054020c03500832d24020c32100832d1c020cb3300832e2c020c43100830a8c020c3bd00830a3c020c5b9008312f4020c4b1008313e42a1403b87f200ee5a3803b861a00ee598803b965e00ee001803b838e00ee064803b806e00ee01c803b87e600ee5c5803b967a00ee022803b965600ee30a803b887200ee01d80418082010e11280438ece010e04a8043806a010e40980439692010e02180478546011e2ed80478bb2011e1b3874e808b2ccc022c063008b0b3410440418de60106374804187e6010659e804187f201065a38041965e010600180418c2a01060338041887201061128041807601063a180418e7201063b38041843a010605f8041967e01065a384c280772cbc01dc003007710e401dc06700770c3401dcb310077071c01dc03900772ccc01dcb350077134c01dc2dd0077148401dc3bd0077027c01dc57500770b5c01dc0790077022418c4035965e00d60018035966200d60e38035812a00d61908035907a00d62788035853a00d61328035966a00d6290803581c200d603a8035965600d617a803580ce00d604f843880630c34018cb3100632cbc018c0030063071c018c03900632ccc018cb4700631bdc018c43f0109008e073802381a2008e208802380ee03e2010cb310043015c010c05b04e1005600180158dea0252003c023000f00fc003cb45000f00e4003c06f000f01cc003c007002b023c00ac4c5002b008400ac01500632cd4018c19100630064018c49f00632cf4018c031006b021c59f4031898e00c601a873e802b0054018c4c500632cbc018c03f006300e4018c0170063008c018c059006301cc018c3d300632cfc018c61f00630114018cb2b00631fbc018c03b068d00560038015811e00562628015965e005601f801580720056011801580b200560108015802a00c601880418082011e5a480478602011e59a80478f22011e1da8047808e012638e8260800f0054003c039000f00fc003cb45000f01bc003c023000f210c003c837000f12740034031802a00c601c803180e600c601f8031968a00c60378031804600c60478031898a00c601080318062012602080499692012602c8049898e012602480658e7e019659f8065873e019609a807a80932cbc024c1c100930fc4024c0e100930124032c31700cb2cac032c099087101665a2805981261fca020c03f008300e4020c07300832d14020c06f0083008c020c04100b3016459e4035838200d202cc3a711e900c64be8031880e00c65a4803187f20cf2011c03f00472d14011c06500470054011c023006321a4018c4c500630084018cb2f0063022c018c05900632d24018caa300631be4018c039006322f4018c4750063131c018c33b00631b44018c1c100630674018c4ab006300c4034c29d00d30a9c3484059807201660398059807e01665a2805980de016603280598df201664be80598452016619d805988220e2a011c6f900470ab404740158072005604a801580460c7a003c097000f2d24003cb35000f1bdc003c321000f005c003c03f000f2d14003c039000f0144003c049000f10fc003c74f000f110c003c03d000f001c00ac4dd002b09d400ac339002b04bc00ac083002b13ac00ac059002b01a400ac0150cb1025e1908097807e025e5a280978072025e1d38097967a025e00c8097916e13ea047cb37011f00e412f4089873e022659f80898006022630f8089898e02261128089838202265a38085897a021625880858a02150a041c321010720dc041c49d08f101be37a806f879201be011809480db01b4037c4c500df2cbc037c003069901b601f806d966201b6262806d85f62cba01fc23d007f00fc036c001028100fe263803f87ee00fe5a3803f847a00fe248803f8ace00fe155803f965e00fe00b803f800600fe125803f80e600fe1a3803f965600fe0e3803f907600fe450803f840e00fe04d803f807e01ba032cb4700cb0194036cb2f098901963df806580ca01b63e3806d800a0e92030c309066d006e00d882c80bf006c2ea401380260a4a029c01302910136009844a8087004c36f4031876e2cc2017c0630411008e0c98023906e008e4218023966a008e2948b48802f008c00bcb2f002f1bbc00bc0c9002f000c00bc88d002f0c8400bc017005f064c19b4023898a2d1a000cb1b000100860c98336803b0fdc00e401b99fe004e5a380138026006e59784c48027004c00dcb370037017c00dc0030037008c00dc30d003700c41e440138046004e009801b8c96006e047801b8306) (q (ReplayFast.packedGroup 6 0x7e23a801f9666009a00ecb470985006e597801b8006006e050822480333efc0364005803e00165a280058002001659780058006001600a80058036001600f8005968a0016004800590760016595800580c6001600e80058032001637a8005879200164b68005800a00862458021805600862498021887601f200cc01900432d1c010cb3f0985006600f8019802a006600c802187f2008624580218926008659780218006008600480218c3e00862d782248033005400ccb2f0033007c00ccb450033000c00cc0730033006c00cc0190043005c010c009004320ec010cb2b0043018c010c02100532cfc014c61f005300a4018c6d10063013c018c03500630764018c02300632aac018caa1006100d654f8035955200c65a48031966600c620284e680472cfc011c61f0047073c011c52f00472654011c43f00470f74011c09900090076039801d803200765a2801d965e007650b801d803a008e1fa80238042008e59f80238c3e008e4898023801a2a32010c39f087d007e0368b4680372cbc00dc00300372d1c00dc00900372cf400dc495003716bc19d400d8342135a003c009000f2cbc003c003000f20ec003cb2b000f006c003c017000f018c003c0e1000f071c003c015000f01cc003cb47000f0034003c007003f2ccc00fc5cd0541002659880098012006e01f801b80022d12004cb3100132cbc004c0030013002400dcb330037001c5a34009965e00260018009966200260e38009807e00265a28009802a002600d800987f20026004801f822e007e08f801f83fe007e2ac83f080132cc4004c03f00132d14004c01500132cbc004c0030013002400fc6f5003f0f2400fcb47003f2cc400fcb2f003f000c00fc007003f00d400fc0611691002600d8009965e00260018009966200260e38009802e00265a38009800e002600f80098012008630a8021965600860318021859a0822004c3f900130fcc004cb3d00132cc4004c03f00130054004c42300132cbc004c0030013001c004c0350013071c004cb4500131b44004c04f00130894004c0090043134c010cb3500431d1418b400987e6002659e800987d6002659880098df2002603880098a42002601e80098ece00263ad8009966a0026004802181320086135802186c600863b980218096110a00fcb49003f0a8c00fc3bd003f0144042401b9662006e597801b8006006e00d801f800e2d1a00dcb2f0037000c00dcb310037071c00dc0150037007c00dc01b004301ac010c06300432cf4010cb2b0043010c010c07300432d1c010c43f0109006e597801b8006006e00f801b967e006e598801b838e006e00b801b802a006e00d802180e600861df80218042008e12f802380aa008e00a8023965e008e00180238c3e008e0728023809a008e03980239662008e011844480432cbc010c0030043071c010c0370411007e597801f8006007e598801f838e007e00a801f803e00860108031806200e6104803980e600de00b8037824e00de159833680632cbc018c00300632cc4018c03f00632d14018c01500630c7c018c3c900631bdc018c39f087d00865978021800600865988021807e00865a28021802a008608a8021804200c61e4863c80430454010cb4700430184010cb49004300d4010c6f50c79007e597801f8006007e598801f838e007e00b801f802a007e00d801f803e0086039812a803f2cbc00fc003003f2cc400fc03f003f2d1400fc015003f042c00fc01f00430f2431e401f803e008637a8021873e161200fcb2f003f000c00fc095003f0c8419b401b802e006e092801b8252006e2e38264802b006c00ac015003f2d1c00fc037003f00e400fc30d003f00d400fc6f50061006e00a801b9fa2006e061801b9ce2006e01c801b9c1e006e186801b9bea006e6d3801b9666006e0f5801b9af2006e126801b8a0a006e702801b8c0e006e064801b999a006e080801b884e006e02f801b9ada006e6c0801b9b3a006e2a5801b9c02006e301801b85d2006e2cd801b8022006e175801b8aee006e598801b807e006e7df801b965e006e001801b838e006e01b801b8276006e01d801b9656006e30a801b80ce006e21c801b844a006e022801b813e006e6c6801b9b2e006e328801b9bfa006e2fb801b85ce006e34a801b811a006e75d801b8c4e006e0fa801b8042006e59e801b9d82006e023801b803e006e59a801b9c6e006e15b801b8d4a006e1c7801b8c1a006e0f1801b86a2006e02e801b9d62006e00d80419dce010676380418a2601067718041855e01061838041857e01061098040808f0084023cb3d008f00e4023c30d008f2ccc023c0c9008f2cbc023c003008f2cc4023c1c7008f2d1c023c015008f00ec023cb2b008f010c2614021965e00860018021861a00865988021838e184200fcb49003f2d1c00fcb33003f2cc400fc26b003f0c5400fc56d003f0be400fc2db003f008400fc231003f007c023c4ef008f080c0294045965e01160018045861a011606480458276011601b8045807201165998045966201160e38045968e011600a80458076011659580458872011603380459fa2011606180459ce2011670780459bea01166d3804583d601166bc8045849a011628280459c0a01163038045999a01160808045884e011602f80459ada01166c080459b3a01162a580459c02) (ReplayFast.packedGroup 5 0x3a500030004001cb47098900062638001800a000659780018006000600480018002001e37a8007800e002e59f800b8c3e002e23b8012800f2d1c2614001968e000600780018002001e003800b802a002e597800b8006002e039800b800a002e37c800b9052002e004800b968e002e036800b80160036006801191ee2cf2006cb47001b285c006c011001b003400bca8d002f244c00bcb3f0985004650b801180e60046357801187f210fa005cb2f00170024005c00300170894005c5070b5d001e0008007800a001e37c8007964a20a2000c00500031be4000c82900030004003cb2f000f2d1c003c003000f001c005c3b3001d001e5978007802a001e001800780e6001e003800b86ae2cf2003cb2f000f0014003c009000f0054003c003000f01cc003c01b000f1d7c003c7b1000f1c54003c1c1000f2d1c003c019000f3f44003c01d000f0084003c313000f001c005c8f71d81001e003800b9be6002e6d3800b965e002e004800b8006002e41d800b9656002e002800b8df2002e414800b802e002e00a800b80e6002e0e0800b8e2a002e3d8800b8ebe002e00f800b804e002e599800b848a002e02f800b8066002e282800b9c0a002e008800b9c1a002e303800b85d6002e1ff800b9dda002e59f800b968e002e036800b9522002e6bc800b9ebe002e25e800b8962002e04f800b8fa2002e6c6800b9ada002e6cd800b9b02002e2a5800b9b2e002e700800b8ca2002e301800b9bfa002e174800b8bee002e005802385ce008e10f80238e06008e011802587f600960ea802583b2009659a80259c72009632b8025805a0096738802586020cda011cb2f00470014011c00900471be4011c8290047000c011c83b00472cac011c01700470054011c07300470704011c71500471ec4011c75f0047007c011c02700470fe4011c95b00472afc011c023004b0d2c012cb33004b018c012c02f004b1ccc012c68b004b0094014c103090d009e5a3802780c6009a010c01f00430054010cb2f00430014010c00900431be4010cb47004301b4010c003004320ec010cb2b00430084014c42300530754014cb35005315b41da402180e6008600b802180c600861fc80219326009200fc015003f2cbc00fc005003f002400fc6f9003f20a400fcb47003f01b400fc003003f01cc00fca91003f20ec00fcb2b003f018c00fcb49003f007c010c17f00432a7c010c42300430fe4010c43f00431404010c4bd004312c4010c40d0043150c010c8cb10b5007e597801f8006007e002801f8012007e37c801f9052007e5a3801f9522007e41d801f9656007e031801f83b2007e26b801f839a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001002000000100022002100000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001002000000100022002100000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001002000000100022002100000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 92, 97, 109, 113, 128, 157, 168, 188, 252] 0x1000000000000000100001002000000100022002100000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
