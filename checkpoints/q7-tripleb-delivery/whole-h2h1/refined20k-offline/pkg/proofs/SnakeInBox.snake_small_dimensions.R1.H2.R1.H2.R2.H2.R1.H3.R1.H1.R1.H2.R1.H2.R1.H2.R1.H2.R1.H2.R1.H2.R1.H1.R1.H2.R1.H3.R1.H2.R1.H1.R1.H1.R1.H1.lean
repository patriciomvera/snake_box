import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc12943bb901e08020e8c1d114650b363ba82cc8767054c103419b8336081a113ccb3044e32d2129c25314710ec640a8200813b02742b28a3684bb28e4140825c875f11d4521409f946e159404f43ab85de0bac0ff436385e60d8a0bac84302ea21221cfc2210bf618dc2f9439d8ee2210a12bc25d1526095a1cdc84b15ba21221ccc1cb14650e3e4df897f14250e363ec8adb0fb90e163f287e3040d066651c84b703f606641294375912e227c5274365892e27f451b436385e207fa1afc113022a080a1aec34d069607fa15bca3f0fea0ada1adc7f510e90d6619d834104050d5675a8ec485570aac68c43538556345a1a8c2ab1a290d3e1558d12868f0aac688426b84d6309a19cc26b18490cde1358c22865b09ac610432b84d6307a148c29118310c8e1488c16863f0a4460a431d8522304a18dc29118210a5e14b8bfa862b0a5c5fc4303852e2fda180c29717e90bfe14b8bf285fb002c5f5429b85362e6a17ac29b17310ba614d8b9685cf0a6c5ca428385062dea149c29316d50b961498b68852b0a545ae4271852a2d6a136cb4d04da09c459f42e384da2cea170ca290eb50b7e514860c85bb28b428c42db945a145216cca290a050b3651582cc859728ac165414b944e052a04fca2b013d022e513808a808b289c02242c5858a290216aca3f10e10b4e3b98912858728fc40482b7913a21ba159c10b145d0abe69687751a5d0aae68680011a1d0aa65fe860917fd0a9e0e38a3282bf28ac0ae815e854b2644519805f14750a8e518865d0cb61efc27f8304854306c432e4039860e00e4187429f96e62dd414ec54f14690a5e5f7822117e10a466068c0f02bb28cc0ae8619146d0a265fe8a8317fd09ce6148c2b04df064c519426b983608dc60e424997b62f6453e8bb080172e7c005829905362f541248b8b17362eac005829b05062f541248bd7177a2efc5d88ba717320a745c44249978e2f145c08a751705002e14f82a105362e7414c8b8f052e2dfc1498b71052209ac1378273051209240058ec31d822c02005c00b161d09261248b1c85130a24593427384e62cd2137c26f168909ae1358b5485230a445b142a1973e2eba14fc29b05320a0c5e08bc317622e7c5d58b9b171a0a765bd8b7314e22dd2136c26d16520824595426d84da2cb214dcb91045a2e4a14cc283052e2df2141c29905360a0c138826d169e2d445a48b3d167e2ce4596813316550a6e14a8b5e85330a4c5b64297852e0a541488b60852f0a4c5b7429596ae000c5ac429396ca084c5b3429184d60a0c5a9426b84de09ac5a1426f84e609bc5994273851209cc592428985120a447608ebf15fd0a460058b0c8513092458d428384d609c45a0426b84de09ac598426f84e609bc591427384e60a0c75f8ebd15f90a0e0058b0a84e7092458c427184d609b4597426b84de09ac590426f84de09c475e8ebb15f509c60058b0884df092458b426d84d62c7c136826f1d723adc57b426f80162c12136c249162509ae135826d1d763ae457c426d80162c1a135cb15049328ac588400b944e2c0a004c0091566002a122c0091562002a121c009155e002a120c009155a002a11ec009154e002a003c0091532002a002c00514be001a11bc00514ba001a116c00514b6001a001c00514b2001a000c00114ae000a110c00114aa000a109c00114a6000a104c00114a2000a103ca2d1452292a101ca2b144e2922100ca29145a291a0ffca27145629120f4c00b144600220f2c00b143e00220f0c00b143a00220efca190015074e50b800a838b285400541c39422002a0dcca0d001506de502800a835b268c00541ab9342002a0d4c99f001506964cd800a834322cc005419b8f12001a0c3c785000d060e3c1800683031e0400341758ef6001a0b9c743001505c63a0800a82df1cfc005416d8e7a002a0b5c631000d05a6317800682cf189c00341658c46001a0b0c621000d055e2f8800282a715e400341518ade001a0a7c56d000d05262958006828f14a400341398a4e001a09bc525000d04d62738002826713940014131800e138c002412f800e1384002412d800e137c002411f800e1374002411d800e136c0024105800e136400241038006135c00041018006134c00040ff8006134400040fd8006133c00040fb8006133400040f98012132c00540f78986002207ac4a3001103ce250800881e3110c00440e7887e0022070c39d0011037e173800481ab0b9400240d385c6001205fc2e1000902f616e800481770b6c00240b98552000205bc2a7000102d614c800881670a4c00440b182ea0012057c173000902b60b78004815705ac00240a782ce0012052c1650009028e09b8000814304cc000409782620002047c12f0001020605e800480ff02ec002407d8172001203dc0b7000901e605a800480eb02cc002407381620012038c0af000901be056800480db02ac002406b81020002034c07d0001019e03d800080cb01e4000405580ea0012027c073000901060388004807301bc002403180da0012015c06b000900a60338004804f0194002402580560002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x30ba138c2e7099a0a7c172827105c6135a1cac8af145e0e544558a3a855b00041878039094a0ab201bc033006a00dc1fa413b844206340ad813a89871da426140c192ea2572041c2130182026c04144c1841213022d6c2ed058628ea2d2c27f0e65044651780410052044223dc871147d11d6521847b152611d2085c10b021d11e623c8a4288e311c452145a388f6290a2d0c6c9146d167e3628a368b231aac51a458f8d8e28da2c6c6c3146d162e32e8a3086d30da451e458780021d2a2c2c7d5147512fe12284be8b071bf451c45818df228e22bec22d0af915fe0ae8a2d0c3515ee00082ac8af3209c51e438d871a28ea2bbc7df147515d643c8a3e8ae721c451f457190e628fa1e6c3cd148115be110813a86cf0d9c51e436b86d628f21b6c36d14790dc61b88a3c86df0dbc51e456d846e18ca2b5c213010515a6104802c839b0734519444590ee28fa1eac3d514810f2e1e58a4087a30f4452043cf879e29021e9c3d31481090612084448393072451941c1838228c20ddc1bb146101de0018076837b06f451841bf837e28c22b3c2210be5086610c8a368437086c51b421d843a28da2b2c86f147d0cc61988a3a8ac7194c51845558caa28c22a7c24514250cbe1978a3a8a9726cc52140098012286a2a0c9ad148514e637f8a388a6f1a8c51a4535936a290a299c9b1148514c64d78a42821304245174107820e28ba239c4731485096612c8a3884b7096c51c425784ae28e2297c5c5145d14b6109853a8a5716fc51745298b8e28ba293c5c3145d131637d8a3886071bdc51c42e98012131214ac30305d22f8c1248bd917b62f942ea8bc717962ed45cf829485d30ba429382e9173e0a545db8ba105ce133414f82e504e2135c1718b3714ca2ce2293cbb1176a2e7c14a42f99b9a114c6e742d5947e221c16a42f785ee0be40ff43f587ea28c2292ca33031a056c153451f947e21ba28cca3302b207540e843a5874a07fa086c10d145d145e027820289af135c5a543c7878e3a2228ac3c71d0d0ba61748bd0853f0a7c5bb44cd899a2e12288c98912c1141e73289931ccd0d0e6c083431b05140e65986d71969140651a86d10c021aaa27ccdcd10b2373a27bc27f114616f408444f5800a080a279ccf304fe33c2276ccc1198632cc65a8ca7152a327a275cd810fce360a274c6c1146d139e38486f889cb0c3c531830a89c7025c04782a689c30b041b4406180c2144451741cf839e28ca26fc9bf1376293a26eca41138a272451e82c10799136e42a8851149d0a3652082c1090e0f32142c6370c7e080213fc27f050a0a3451942858e5a28ba13fca3904fe0a1451b8731145d13660fe81fb03fd0cd61bd885914790bf619a8a3a853319043218200852f29041d0841107990a4610484ea851328dc30a86d10d890a0e40187ff040109ae51f887315d221ba005c28909b209ac148829318160a5c0058b9f05062e9c17e82491771002e17e824905322ef45e9800b17d913661398c348513312462384d9186e0a2461c44d98526301c1918339062b09cc6194293862a13641748bd305260a645df44d997d20ba45e78bc5178e2f9c5ed8a7f17b10ba61498bbb173e0a561368ba2852709b41418ba884db0ba426c84db05260a5426b826c89b70a7c5bc44d9899a2e1a26bc4d909ae28bc5a385111691136651d8a331692018c5a344d7968e01845a444d599fe001c68044d39a76001469e44d1947e37ec4518df88913290472d84231cb90f1e52083c71d0a122474143c7878e290a17acea5048a3a9a14dcead00123aba14cc283175a0a6c266829917150a0e17a84d1053e0a0a268c4cd171109ce6148273147219146154217842e28da267ca3303b2014c1cc44cd970202745c144cb97b22f6c2f281cb8bbe081a0e3c4f10b25029e51981c7014e072a264c207098f08b410144c3926e24721edce3f07b63902260c4f109d512f60ae809d0d7e085a25ac6a1146912c61a48345040512be6598cb50dce28d210fc21f146d12262448a4088ef11dc52144ab948627b446689ac8953195c518426f84de18f451c44a78b9e081a06ac30f007229041ea83cd01aa02b410144a58176080a251c773109901860308a3284ab095412f8a970e05066e426819b1085128643a8a3e892f1774527448b91a62562241ca39050205e412b4231996608c465a44818bce17a452744698cd219b45274401946628ec200843107920cbc0e380bb014e080a1d8c81707610f1e7418e85078e271c51e44658e221be2229c86910c6081a227ca85039911364958931149d112e46888cf04010cce1998a3a8893319463d410f821e28ba221c84d158a212a220c255147110fe1f08a4c887b245c56d891a887728bc14081108867167c2cd442f9cde0904738442b945e09f4088419b82a2066a214ca3904f60ef2213ce3f1c8224dc49c820687771dcc4f683ba883b0444517441991420e6a085ca2f14e6042a04ec09d0ac628ba20acda51b7108f6702823d1c0d0ff674783fc881f28bc140810a881b2a9423c4403874211ca200ca3b08620cca1dfc3bf1d310ff61df8e9687ef27ac4f18a4e87eb1c442ca43ef94621c4431d81679462195c0b3865487af18ec4b043c593da0f121ddc3bb10850f26519843107310f1e74184911d090f163b98842877f3a4c1218e94877720441dd43bd9472)) (q (ReplayFast.packedGroup 6 0x29045fe8bff05ea0aa451a42f5828a28c2138c6e904e213fc17a46e994620bd402182708dc737bc1c58dec8dbf3a8c14d46d9852a0a4a2adc55b0a590146028802f0ad1050e0ea81428d1b28e4062868c8dab27bc46689b6873f08042258617073d14be07180db06d114ae29781390a551b3e55d85948ba317442e98a4e8d9b108c52046cb8ba21c5c2cd438b8716225451e46c9806a15a2363c0df0702080a34ec47f08f9061e51c827b0d3905464218187109a054410346c58ac2210a361ce491c5e38ca360c3490609123e62f81eb18c10a7e626834684db107c24784be849309b4124829e8d7f362c35ecd5f1ae91ae662f866518c1077662f81dd18c11a4e3498a3a8d63388c71946af9356256a0f8cc89192107be0f781f103fd1ab602981c884c709a41318a4c8d531b3c35441ab946e1b440d546ab945e0a0408346a98daa293a353cdc51bad1a966eb8de48d47346c1628d1c8d4328e4140869d8322094a164c2c90af5061e51d8767109a061c2bb469b84fa0ef21c2ca3b070a081c3b385768d3325ac4b98a4e8d2f0a144ad46959c6e391a349c773132215da348c33504051a3e31284a5077e170c18a83fd06711a3651c826509051a2e36982068d13324465346718cd6158a1d9ca2f0ac221240ba83b30a5d19be2a1852c84b328e41298a8904b119b62ae852c8ccf153438c859284ef28e4131827704ad12464ec84911479197e2e685490b2d168610c8a85043506ae30a85a0834b06940d5895c874b121c1d241c1946206ec54081c08cbb18e431a82008cb71c2431d87028cb306440be8a3104de119232bc27f04f6160a227ca33089e0e621d2c4910a610e8e1d183a48cab27bc51b41bf856a15ea0a1c143037d194e0fc81f703fd193e01a86308c8b0ae42bd463d82b615ba319c1d503b2080a318c2c108420c1a317c3a90c5b121c23e449189222902315ca31007a07640de4629806606542b4438f91120e2c51e42459116091438d838e8c4f388471a461d9c4238c21a7ce151be20d3a307cdd11bc117b66d68dc28b9336b46df45c19b0e3672157c2af1ae116fe6ad8d7089ab356c6bb44d389aa134a2deccb9199d16d665c8cd48b5f1324651453b991a328a291cc8d19510cae1958c7a84e709cc62b44f3987a315a273c27318a10d1e61e8c50863b0b942e08d8885cb0abc2798d72855f0abc172831d068e348a157c2af1ab90b9627382e50b7e339a273c4d70b7a334226bc4cd0b6a32ea266c4c90b5e3292264c4c909ae323a264c32b099a31f2195c31b0656319a18dc2730636314a139c2ff04e630fa02dc191147205f40cb84e7146100b6007800d0412016c1d5802c868b0d243f687f3068a1322290c8110a86084c343855d0a75147645885228977266429044b99332261224eca0b0c39126e505851c891328244ee443994121d82217ca090c1d0e5e50485ec851f28244c140a9851e02a2026c3970099012e21c804a8123127404843e98976126a1aac4bb07d10b4625d82d0829b12e40a6408d89720232136c26d0b910a7e1368bcb053e12245f042ff84da0bfc1aa8bcc878f10bc1e344d189a20f1a2e2c42f0b89189626885c48c4738f472646219c76393230fce3d1c95186e71d8e4a8c33386c71646119c3638aa306cde906a5182e6e58ddc8c0f37246ee46059b96376a301cdc91bb517fe6d28dba8bfb35f46c945f99afe364a2facd7f1b2917ce19b8d668557336c15545f199ba0aaa2f7ccb1198917a66578cc48bb332c466345d799063262005c00b18e5172e0058c708b932f2c17f426d8b9209b45d245c997422eda14dce9d05350ce674d829a86473a7475043159d363a82149c29318b50b8e1498c5880170a4c0058c5c852b0b8c62042938b920c5419c8323052a0a4c60445c985c631122e3c2e318850a6e74f829a877f3a441df43c79d020f1a2e2ce7f078d145673e85148b8739ec28a442f9cb210ba268ce57085d129672984a487eb39441fa43539bee0d4a1a8cdf506a108f66f9823d09a237fa11ec23d1c1517066b784f3855e356219bcd2b066d0cb6694832c863f349418f44d39a420c72157c34709e6134c68f82af1a61134e2698d3e89e7352c6a642ab99de0aaa180cced06010b9e67482e689ab339417243478b7e0d1c26a8ce309e633d226ac4d51a0516fe66685bd996e16d665085af9916135e63c84cd98c60cae627831b84e630ea17fcbdf053d09ce244827306560c6c6008bdd05fd09ce1398c2c89132f241aacba1176509c659c827085eb2cdc138429b86aa0a6c17a8eaa85370a6c759435586aa122417a8ea889130a6c758442f885e39b42448e62885f10bc73b44a5894a39ac2448e60894b10bc73a43f587ea39a42448e5e87eb10bc739435386a613447014353847a383a1a8c35109a238021a8c23d1c190d3e1a784d11bf90d3e11e8e08866f0cdc1a782af1a710d3e2698d46866f352c6aa432d865a0cdc1578d36866f134c6a2432d9a96354a18fc31f065a0abc69a432d89a6350a18fcd4b1aa10c7618e831f055e34ca18fc4d31a810c766a58d4e85570aac18e84f319f90c7626a8d0a86030d4c18084f319f50c0626a8d0885cf0d4417384f319f10b9e26a8d0685cb0d3c17284f319ed0b9626a8d0485c70b8c19b8295180a0c7a171c27318610a7e14f832d063a0c04601429f84e6) (q (ReplayFast.packedGroup 6 0x9f421587d380fa086a3e8c09d0b3d1f3e51c819308511f3604c810c8d0f0d2c51e875a8d0b1a1434382008f9719e436a43eb886e0fac4b047c98922121c2a545e1884629022edc5db0bc2109a3e3cce10e3e337a149c293189a31523e2ce3f0e7e390221bc437132228ea341c2bf0795076e3418a3483af076c0eb8a4c8a8b151429647c390862b9c42247c192c62b3c4ac456f89b212d42b747bf9b6a391c6e28e371bae0d443a94759947e0a0c3ac47bb93ea002234dc69b14711ed614e859a8e2b010c14846a3854a0a9a260c0ff098119d651f880911421592260c285098117be03384e0888328e42208a7b04b517662f785d9196632d46558c9f152a3272317c4b5090e11d230cc67514850d4e3178a4084ab09542c0434f869e186218fc3530c310b9e173831e85c70b8c6364293852631ba30cc7150c310cde38a8e28865b0cb435183371ad11eb61968d648efb0cb46b142a189fe0a8221bc43714651c7e38f8a3488031df451f405580aa10023a2c4910e891db63b68a3e8287050c518433f867e28fa3d5c4110842108c518863b12b518a617986288ecb12444ed40fd820603f2336c80b0cd90aa63f684b10fe60aa239fc3e50e7d1c1e3b28a388aa31c1c519453f8cee14fc2a8852c84db0e1c13646358cfa17ec31a856685c30b14170408b853a022a334c66918c113ce26b84f28f5328fc44384a089d313a451b453593da14d2087ca2f021e29ec0844783945e0a043c147a7883e106c52647a5948612dc23943519bca0d423d1c8d3119a11ca02ec05d0ad11e8632281fe89fb13f427f83068a9f274c2a7467588e615ac25a462f879e0f540a284230aa918b607e8200896b0e9c1d481fe873f18b431783a703fd07b651a84b50a6d0406519805f086e0e640f681e7149903f608080fd0cea0e7a1adca3f110e0d6a3cfc0cb019a07fa308c34f0c211e761c18a4c8f231e4427c8a3c80c30184519410d945e0434535841c8e2f374c11ec7171bc608f23cdc7110f111e6662f846918c11e5e62f81ed18c1175609085d5145d1e56517805f081d16862d08a368f270e3c4438a3d05820d9a3c8cdcd0702373a3c7cbdb17b204843808a2e8f1b28fc40688a10ac91e2e3938a2e8f13131456b85808d4b371435283508c1f36045518d8285eb183c17a4787947e20342b24785949a10b40ed83988f07017c08447818c8223444ac477f910e21ea248c49114691df63b785648ef719dc2af866e85a7264416947698a8619dc3b444b595a212d2069c0d304051de651b8c9d0a06329c65e47338e6628fa3bbca350e3214023b7c807101608023b6c8070ae51da6405855f0a591d9e019830689db330c2768c9d194d1d9612d8a7904a51d8e51f88091142147a3b0ca3f072a202428f475f819a15a23aec4f105211d6e51f88010eb3221c2b9475799960944664443f9c7e39041ed843e8c1332cc3868cb486130c2c54d830889c30e3c44384e1147905160a2860914611cfe1f18203126e1cfa3a2c9c50e891d561c784a08ea71c54713436d95360db23a8c10714ee04223a7c09d1085050651a813f028228c438485368e9b2274421474b93e226da3a4ca3d06e229bc1b5474782b6085a3a2ca3d0e8a0b045204745947a0e241b8473194661cc402aca3b1466015c218833300aa0f223a1c70b0a9a164a3a0c68114691cfe00182068e7b290416080d48e6f1dc42c34219946e087453982188e6b017c5174733911a15ca398c05f0801128e44e84a28e5b0e3c4418368837b28c40a281bc8dc70acc0378106828b0514520467b9ad628ec6c58d8d09d6355c2df41f58cf607d451b44a78b9a129a347c2c108220c1a293ca2f0a4e2b0429442bb911a15c208cc2bb061d045e08b81191499183606f82028807104452040639486121c201406180c6018451d45c7860a2a8418642a9846e081a14ac2a9189a28cc5188c3903ba0a5462a8c688a0f141c34744d18a0e13421a7c6e30c190bd617a86e3069d0fd628383f4847b1b8c11e44d78552171a269c6a309a50c7e351831e84e30aa413884d719a90cb6351832c8be71a8c2f942e385520b8a392c2a9052909ce13882a904e50a4e154829285cb0aa4351827105c90abe13882a90d460aba2d7c2a904e216ba266c2a904e2133218ec27105521a8c18e8d9c89cf09c415484e68e3b09c415484d7199d0cae154827106550c6e154827106350bfe154827105fd09261548271049113261548271099232a22ebc00b0bad18962838624878f141c1e345c58a0e1712252c5070949186617a86188c230bd430843518dc60d421a9c6e31bd60d4a38bc2f51c2d1c5617a8e188e27062c0c781fe8e1f13b46438c908e1b1b9437082068e0f072454681d0868b36041a28d828e032f6c2ea8bd88dff28e40c886fd84f6096a37dca3109e21c642aa46f984e20aa4626832a867f221c2b9433d867a0cfc52646f7913a21ea376c50909de0a42375ca3b0686363a334cc5f03ba19a451846df85ea1b8c70f8d6d147635846ba8d911b4636d46e28dd71bca0d4470c8e270c46388c70b823d1bc6374c6e08db11b421b661a18d8a8c47141c71c86c30c4617142528697877e170c1fe86de89d3163456884e88cf719ec51a45cb92ea1a5a005c2a90b961bac62586e90db2002a375c2e300151ba60ee8c3685eb38444698e128553) (ReplayFast.packedGroup 6 0x5dc0ff471d8e3a134a1b2c21b043e05741b248eb87be0f741014899913238fa474ca2f0baa20fa10bc6730e0501c610b80710439230e65e85b4892f38fc72089351c82109c2ed892f092d07d646181f485cf36f46e0427184e20b9a473c6e306b1239645084a091c7121c1ae85a28e7312d423944bb89761ce2309cdd70c25238644e869291bf28ec3b9884a91bb04d410048db947e22742b24865996632d4257886491b32904243835d0f4505a60b48914864f0c8419381068bef186c2fb48d7896a168a224c4490a452356643871c9053221c41448cb8f5228fa464c71f03810a5614a885090ab363442a48c78e4e22aa462c27f0a71230e2638cbc918328cc62681dd05c922fe5ed812717b122f652083d515020f3a016c0cd005920860bb88208d7f2f64094c1290d7d15162a28200898f140c64f43e39c7e390421383e507c6131a45dca390e0e095c06484d89173032c066879f027e15ba42bc03d105908ae6598cb50456215a0fbc17703ed22de1438106916b00d418548b387c60f52117ccb3196a1824117822b09e9188e3118e231c3d0b7603082dc9163098412f43d187a22aa41e5481d9aae28ec6b683430b81149e6c08d830fba2072286c50d0a4d226e49685d08cf730e45188a33189a077444d460f90aa183c33d48af9aea228a155c449055522b666b87ee915719cc3858582914b31a4428431386260c1a08cc33b0231228e6c5885486270c4c182489b868e1122155cc930555156e33b855a9133159c720461386a2184a44ac4491925224e3f0895c9123112429d443d8c2a24e421e451587ea0ff628a83fc911735846ba48899b1621546d846d98db221521fbc3f7136d220e00284ca90f31d4c73c887890ff334c173487d8892324c65348799c6e391c25286968d7f04ac52646958d7e2152314c30f14ce0c32309c61b0ea617de34a85068acf0f8c1f282028187016406186288a0b17dc309856683ef07dc410449b8936141243bc6151272245243ac9c50f9521ce0ed865b146921c64e989cd149d17062df85c08ea31d44517486f99661b5c65a486b8ed621aa436ca390c761a042c0486b926e24521b0c361147d219636e8a4e90c3279c527485d947218ec2c043618fea221c2b9435786ae0d842d1485b83b607cc2c046bf9ada28ec6ab83430d7d2166443859290af1b5c101483d80fe080a36ccd6d147635846ba86d8801322b4004431d8fea0c72414c8a110f520964fb82d28d3b209441e859684b7096c51c427589261a7212dc26104ea096a157c2af0b81209e4978935149d05ae0b58200903b1fb410347c38ee61f0a3f5cbd90f1e013c10146d18da61b4435487eb040d1f0e454856113ee1f0a2e1c5c307f911fe521847f092611e23d4c7f511421ea2155c82710520aaa311c8290c451b7e41488270dbd1be640e8b9f0df1141e41485068b83209c2e04271973e207413845ff904e17fa20ac827082909ce5cf8272855f2e7c40e82ae8b5f2e7c40e85ae899b2e7c40e84cc89cf2e7c273471d973e207438e432b973e2074195431b973e0c6a124cb9f0491112640e8448899320745cf84c88baf20742eb400b903a002c6418c9a877f20a41df43fd90520ff242ac8271b41214e40e8c8090a3207463f484f904e368a0b5c44b0c2e244a0b2c16502d62452425ca3b1152143c2c2484582ba0b4a2d1ca430b462a44239468b8da21a2a420ca3f110e15ca016c035005920fe04c8108907b0e2c18346f7828a14da18ec8870ded0b9640e8827173e0b942e0882b06391a5e41485c50d2d001e0038a4c907722942b845b58b6a0b9a41cc5e112b520de54f83048163037c0588202906b1c9c418c6730cb520b62108304905735ac3078d6c90533a2c4fc8e8c904f365c51f880d1b3113b665684ec8a67121c5218491074a2bd429948258b2e2adc2cd46d78dae08bc51b482382fe28ca410c13f0c79207663a81db18ed1c3e51b8c9f19561c3a3fdca430ff611c23dfce331ba61efa184c03d06820c2240cc2c1096a008c18348178ea638da40ac043060d1d9e1c4876686230e24188429794820b0414b45bd8b7a134a409ca410582204a021c4ff008628c2409c48707a920464468570901f0b04187431180760c42402ccb3045632d2401c84715d621122c3c2010ede161a3edcb9f145e2f14380831a85ff2e7c17f41f59926329c3ed41db83ea076c51c447b850611ea3ffc77d1af11ff624383a100c62a442d147fb955211da3fbc67d0cfe080217fc2ff04921c045e347f38e2213122b3c6410acd013e015804f06151fc66c084b11b051f1e1738cbd19a50aa66c082a91b051efe11e8e22860304fc1e6407b86d201ec1b842e78f8e0b9a155c7c70bb232b41558cc10be6335c2fe8301082a1df43018d790c22363c30d8da30f7e141a269c7c709a51fbe3e383008be31f1c2f847e78f8e0aaa172c7c705c90abe3e382ae863b1f1c18e44bf871228f21b2c36505a5121624284be830f28e425b81868e9720243a5420b8422082c15347e5945e017c35547e3948620242a041f1998213b428181f08fc3108c46983cc8e1b0d9448a46ff8e1a28d20c3ca390dfe29e40c347df98be19ac63047dd9b021fcc6c147db997e321c29d47c59c7e390449c87c4828b051451a47d9800a081a3ebca41052e1044056c0ad07a91f565178a370132)))) (q (q (ReplayFast.packedGroup 6 0xcc00841cf9466073c53681d0930b18ec497498393220cc41c98a3a928315844fb89408ef30f7c142892e87bf233c4b1411787be045a352c1f3146a321c3bc456b85f2000c12d40958d4a1d4a042c085012a15aa19ac2bf066a0d9a4a9c5e1125e104452044ef89de142c14847ed803a0d12283cdb11b8e182c308861b12a6141a037c06f0b4115064c88958803727b400d8ad50a811b7645186dd0fda3602332c6010cca162a4c0c1710b15059e38f826502cd213e11e884f1ba9248e26d885f06d9035e06b8bb09237264451d49058bb61b021e5c6810e16195a05fc0bf01be0f2a472ca2f0e561c8c1fb48298086166a40ac2f30c9d09be2c08583146609fc02f82a704de05fc518478985da20521e2c09d07891a0e1b8838f0ae5191e3cf847085c70b8c62f82930e4a30e461b8a8f18c113fe5198a3102fe191a24cca3713f61262211ca4108462602022ca3109fe011216cc04305b1131e3418a408657131c51a427180ba09c20fac7f51051017619581f48023004402e474f86561d3a348c91b14650cc64c883308aa3239451f45258a4a28ca2a5c551146504f6007813c88e3241451c4013801e004a206ca43081a11c2298ca430a962bb42984303860628e2041c34d0105034603380d10115154e13f89228a6b1e2451c425b8d223732010ca3903e6096a00dc5351485005e00d801703c50076010801d03c5137e2f0892e87ef137c1fb453d8a7a154a2eac5d5040525fe208803892ef25dc51e490b947218ec48546c593ee1b124bec23705f11d1e51b827b0e8d25ee4f6884c92f328e432e890a8977169425d82da91bb04bc4bc415782ae2372341c5670d06080a348cdcf0f221a424bcca2f094e081c2ab852892ef0ad41b444cf94660a04267491f83b2247a46fca3b1322237a4b8c03b060925be466894c8053073c01482a6860713145698302925f24bc4ae496d921a259e54381c892c328e426c879f0d41020e0438082901f1044407495f947e202c46d49579b8e182c308861b0c4a0a6c2e184a512a7391c71b875306a225461738dd8929b26443e0494b872a20242b24111814e0e64088820290bf217c4338a4e90af0d0442b4949871e2234187494789f236aa3a7c1f510fd0f1644e83c4897b1d3c20e43bb897a0eea3ebca4105821f5a4a2c02b004e04224a0c8a1073924ae03c892a8827290420983018602290249fc2f905e924f603d80d4927728cc0be8431123524de519843100be1492198ca3b086e0a941978a9f066124c64ae892f95e6256a23dca3f08f524b60ff83ab00bb1c4c02e436d947a0db41b5492b947a02041b684c883e332443878cad03e10aee51f82ba925301b4087807f00ea0daa036c06d00e60daa493c54d110e165a492ca3b113a1dcc2c244c9810201e41b542338e3e076c119858083eb0bfc26b8c55114a324c26481f514691a5e72384a50d2d22de33f852c898f1334263471d993e1c72360c6c11c7d2126517809b116d154e2a9852c891f228442441e398be3184519848f03c5248e04e85b7020d2486521880909551f8e52189ed0fc5247e0f584a89237076402b844e87a31f7c1f140a5815602941e840ad815a0f320aac6ab02a92316517805f0f2a231415940bb866602ec197490d84fe24322a8c1590aa1246642087f5147d085e3938216921f1054301452b947e1fd416a43b38a560eca483c15904051496143852483c7078c1014155918a041a09ec13d02aa004a111c223067906560ca8906921b0574153459f8dd222922a8c1e30aa116362c6859f15ae28da376c6ed040115762ae884285fb1dd43b982fc92171c243fb8580853f13cc14f88508f9b28bc08987cc920f06340ff4339990e324419c8a34920b1c2c2c04901997a1fba475cbdb17b2049c47548ff91a62562463c249118e2f1a475c78f11d61afa24dc91d1596246216ec49b05b920ee41d8a3e91fb363c2ff48fb8b7a140c51a45af946a16bc47d44eb89d6355a47dc5030b79224e4498958916b28fc3fa88408fd328e40fe80cb04b11b463f486d0915f0bbc45a477999221de2424c56110910c8e51d8d6d068622ba14dc323053523e6385870291ef07f447b46bf8d7e2f6a263c5b5098e09c20fcc7ad1af1020e0fc808291ef07ec1b1448197b612045ec43398a4607d218ac315067123d63bc887e91e709241a348f19b1e214a427cdbd0b911f7604d856a8dfb28e40bc86fc8dbb228c42a87dd0b7e18242de45f1947e2284250456f996632d425786dd06e90c9e517832701360eaa009c015002615ba282c8d10cfa1412196c5f106591f9e3f3832c8be717c42f943bf8fce17ca191c3bf06450c561df83148bff213c2ff48bd909e36da429c84f1b690b8e171885285270a4c42947ef99b21fba428cc6b10a10d4e45e835291c7238c52148ab915628e2317c62f148523be4558a3891ab22ac51c47fd8ffa290a39ac89d14760e5445087350665130607d84c0918f231c51c41f7875207da3d4c7a9147d20464088a3e87d717841f542a1828a0a8216fc14505bd0b2e3ba82ca829705140a5451380c228b428942db80c20b6a0c2c06d00ca022a058c081016100b60c2802c89a7235426943df87ba0f7c1af48ed896a238a1e8c3d11481209e10781d08d4b36f435246c1904e39022bdc2c70af5185e30b882482f700f4360417782f6) (q (ReplayFast.packedGroup 6 0xd0c2fe44478ea61a5a1b7c4370731086e03d836f088e086a1b7c08100f20dba12ec17904b911de0f888ac83ab28cc0bc81d4865f11dc55583ae81f703fc07d832e84f309e4458474d83aa28ca0ddc1bb1461161e3b885868e8325f412d40e781ce3732399ca3b0266261a242c7730e991096210863b1461099e13384ad084a12122fcca4308e6234c1d085408beb17d42fc882b1af10d1e17f83468dfb1fd43bf46eb98aa2292352c8ad0fde1a9466443b79c7e0edc52046d785e61d9a351c7290d5117be0f986fc8b6b09c46af459d93da1fe44db4589922e2bcc48a455d911e09422aac3ab0eaa193a29eccab198114c651f825089fb1c8438144df910e13762a6859c8957234c21b891c87fb220425041d582b207540e741bb807a07640dd43f5802a290200dc01b1485028e6b687ad1af217d4375841510a6371430586110c36375c1a887531c6e391c25283c7062a0ff41fa8e431c66388c11e8dd301463702248c53d040d001e6e68dcf06ee001c42f44798e2211e20a4c1490aed05d62b088a102e911e631d8702881b228436243ed8ed20a6447c43e9947e221c12843e790161572158c2b10af50ec60ae831886ab234c1f6883885d310d4174432f853202da18cc061086e0a9a168c959086e0a9a051cd5f014509462b88aeb0ae509364508400848f1dbc46d423f990e0caa004c9f30e56263c00442398a32080a05cc4370d45028e1918db0802b00540518a43074e2aa41d4879f147e28bc45080b911a61eaa05cc23901721e342f78570847300540518a43074e0ea451f879f145e232c45082bb00d60e2c2b8406b947a0b04554881900d60426033836881cf217c6e740a3802a234c051806b00ce032c51f8a2f101222843d484a1147a13843a084908147005451f88090cea28bc06684b509561bd400a88d3019a0e8c05b894b014502de4c889588147032c126823f091610dc15282a701461e7c05c80b7065d02e605c802503fd011e40284f50c11007e2c585890b21005600f80151479007e51f88870fea15ca00ac2d1145e031451a8a3f0196042400a802504a20934123823f047209b400f824704a20b0c18c401f94760bb454f83ab0762290c2438473101a1e1c2b98841112e227c1c7888f0762290c24382c10e16007c31d8a3108420c0200fca33027a017c24382c1125e1784182804307d2051409f808f09c6162c51881cf086a039c0f381eb08d2204c0228243126a011c0248a4d06aa02441f3801f06e6022c1b343e9925e178414643b184420b0434088cd1466017c2068437054e138c0ad8a3713de1f2423c86430c760ec451883e90f9511e649785e107991036340822112c61f044ac85e11462190c09f85b5076213744db43e98842137218cca3f1486121c2398317913a1e1a168c675048e094451f82d111421e1a168ca3f148611cc2438a3d114209aa112c975130906fe3d887af0aa906b63c3826b00c628f2084ca3f111a1ccc5758570802b0d8451e8015090e290c51a8681124228fa01cc3590071005600a8a43147e24843408a3481ef1e3c079c6b91106078a00ac251048e005451d8075058611ca03ac479147d005651f801505762bac399401584a2091c168823904a20d8451e8531145e28fc06580cd018a0934123823f071e208400a80750a6228bc51f823f048e09341288361019a032c1c78821111e220451e8a350d0223e401c80f3119a1a0451e82c1147e01ec406878708be227c4f689b7137603dc3908a33149e102c4c4895881ef28dc04c822481e70d640d681ff06ba06fc18c8317014d01d6206847306ba1e1c51a81ad0e160e541608a2f00720d041ac8953060e0a341ea8301008603cc022829100ea011c030810907d2138c04c80f709310b4651f82d10ae511e640688da87af28fc406857285a320344048472844b086c03c808106cd06b609e8a3280730b04187880f09bd005651f838f147a09b44c583d7146a28fc447838f002a1784208892e802b1c4451e82c1060e0c3c01c84fd06761cf41e683530602051404782a1008a155402382d1002a1a04339840d146e03cc24a8099067a089410f4015835a28fc110876f0e221c0c0b886d7040210041ca8375089600544fc89e508f1005600a82cd0ee20cc449a891c8daf150c337877b0b22027436b821e87af28f416081ff06ba15ec239807b0e7a23342f0841107d60f5c15280a707320d6410180310619262e51e82c1146210844c58a3108420b04180498b86ba01ec39e482186c228f41608531145e033412682390c7628cc51886290842050c1ac807b06ba0c02298c361147a094412387631486121c51f8473101a22842b244918922121c298469d871200fc318466d853a1e4a205c4110862102a246ca3f101215421beca3d091a0df41b34655861e0e2c32a40af90521a72055c0af0156073a32ac30b008613942ca45b59042195219cc5430cd90a7e21b80a684e31be4643853b05fe0a7c19c8a350b6a09c44378609000a078a1d9c6150765261e44e85848cb3064432c8a38918f051414648b394820afc4594465947218ec23247318582215a36ecd7511461b746c1467b990e28d46538523193e231c33d46979c6e187c34b418983120bcc364412193f227b43fd407580fe01d409087930b2903263988a3a8067290c4fc89f708f207cc51b40118192) (ReplayFast.packedGroup 6 0x1ae444844079aae35d436e88a30fda22421ffc27f00c2196420383ff07f610241f984b7073211c409a863b0c821d64518897b147a0e2c347ca41051a067c3474815828e04dc25446598cb229042058a3b147e257c46d8815100e0a6240ac31d08e2227403a81ad948228f424382c1074210442b882c3071606b447b893c901f28f41608487093a01ec4cc40d3947a0b0424e880f12fe01ec06947c9912a26923d2c89508911ade1bd81e28d6b1ad435b88428cc7198c07344b9827212e216aca3f0fea0b5239fcbc70b762f1234fc69f0b151c3601f882885b304cc16c466d92fa19b22b4cc870d1215a237fcc9f194e28dc48087ef008e1b8664388908ad321d402387c68a0f36ac2834037806e15a2359c29d01d620a22dac93d079a0fe42718362803f05bc0b8801e8aff122c1d383a9125a246a29bc9910f01046e443870b02361d0a1d1ca41058220541d142d9826e0b62277c3a9060112e609b859a837b06f42c842dd82fe0b7224eca3d0582121c1b842dd82f211c216cc2dd05b111d62d3859a845f28f4160848706d1081604e8a2f0aa61aac46a41c399960fd466441a5978e09246438c91194e28d45178271118622fc1174165978e355c478866d055216d20a7c581113a2bcc46888cd11a62a443d2895d0bc20adc2988565147a0e3c0e1876f034a290424387030ee627e4277881305820a34056807b06d20dc40a2829d029e0a744fc8205146a164429b86ff0dce1b843b2886b13be12742bf414f82ca057438689390e7e1f24401814f0b2105960a28a9113f2164413f86b3043e0274401816508a5069646982b7147a14c4579895d0bc211d44638a3115e6257444e88cd11a614c40e1838f056e28f42f08a41053a164429b81b70eca278425c88fb08460b040d2807b06e21a4c398860c88eb13845204317890e0c5c23a49a9802a21722f1c07710ad009e013802b0215109620886cd084a256a26fc5c1100a21bc3f8411b8236137a2edc5db084e178c36049a7868623c24d2cca710e9111e1a884468fa728bc51b80990fa51f8e46987e28cf733245198a3103ba0a5444a867b10e9268e4068a3e924b0dc43a4836b053a0e2c385859280fb2644492406f80fa01ba4d0c78f03c5267e1ca856480ef0e3c2b9405783b2015c03b479587ea1e524cec535002a231243fcd5f10fd137638584dc841b083410a810688170e8420547d38fa6043209dc347112216f46b58a3b0b820aa4172400f801e194c09d499b91521b1226acd6109a9254613f872704a5207e4a88a3a8f6f207c3db82e090a7263c3dd4197832e28ca293c527068628ea415c8f3112119b64788853105635d2209c01103fd0e8e0ff83a30825163e02188290cda1662272c33b09c90af619d82bd061516362c7890d0b1921460a28a41090e0a5a30bc8d30c2d0bfe17f8851189a0d1a3bdc77b146521d66438a350f8e21d42818c9f112126663d8863292a322740a846238926125419e423d9b8a182c30889511b82255c1a88e3f1c82188c49c823d0ad6374a4cbca3300be0a040534995945e2f1438084e69327229437482488c470cdc311498d91221ba4279498b83f21b7a3c5c4d30b81071e38881c684df09bc3c585828e1f1be43874987868e2242368c6d10d151216405848487a728fc44e880b0ac90f3e1e98a9d079d183640980ad0c19183e44c861f0c4a0a6c2e184a51c8e38bc71b42498492214462688f28baf135c44a860f186d11de2eb84768fcf14ec37c85d90a7a1f9a45ec53b0df2176438787e684e725dc13948539b22214a3d6cd91117917fe6c885fe8beb1eb42fa497d8f5a35ea3bec77d0be921fe3be8d7a8fdf32fc3f74875997e21fa171c2e3192d002e171800a85270a4c64a46f98526325a29dc2930015148e37c852289e71be429d44d78df2324a17fc2ff09e50fb617f84d684930924279423f8ce60fb202ec05d047d07be00681ee88170bb42054335866a28f2195c05d06550ff61fe8a3e9003200443a43c9879228ca12ec25d147115762ae8a3e8bdf17bc51c486d930e28ea019c9ed006500461778010870f21b451c432f865e290a133c38704cd0f9e45083e692f7094451f413d831604f23d5c11d0f5521ee450876f10f511de2ec84768fcf22b43f3447788ee1f9a4bbc24909ad25b628784c08a7b28dc64e85030a79011e43780170fbe011a272c2bd09c925a6450840092cf28ec46f89910896256248ac77312f51c76269881c899b133438e48fb947e2234128486d8e1221b2458c0850405072615284371466072454380b8910728cc13f815d12d9215616484bc90730bb40ca840a82a305240a844bd85660e5425e42e98f620e62145c28b07260ba238ec8fb0e3920861608766903328bc02f88488ff328f41c4836905822902288c96b0a2113d63c788bf09ea132a382ca2f018a09f43e646ad946607ac51982870d5913f6339870509f905260a485848c1f077451943238646183c45145bf9146215441585be8a8f0dcc10144bf853a151c25f89768a53166409b85288fbb07fc01a892c8d9f28e431d86ce87fb225c1fe47c988a6000c36347b186f20dcc0eb479b85da064420543c980be0f22367c79b14711666367859885532f6c5ec878f0bbe0aa23d7c98912d225923d5c1310dfd07be0f787dc8eff0e2c41d477b92ce0a9a34bcd6d1476))) (q (ReplayFast.packedGroup 6 0x377c11e403784fe00bc51b806105ba146452080b511a60fa451e848705820ffc385847110b602dc1fa826704be28ec13080b3074e0ea43ee8a3d090e0b0403088090bc604742dc85b308321d5424e807b006d047651b8849133d02ce3fd8493092a1e141c1849d10ae01ec2a3403786f6080a017ca41016a38bc1d483a711a63134005873f12ee31544c982e30bb2355c38785f3146e0fa451e84871b56387c1ff8e4f1b7a09fc3858a31186e18ec4d4885d11e6216c05b8a3b1ada0d0c2fe8415005e268c22d846b069a0d7473c8ddf07561c4c496841300a22ec432c86ff0ffe23c46e2811d07c6226409c87d30b1e16cc1c08418805f290405a88d307fe28c431d80b714761c2c42e89a907d2387c727873f189a25dc62a8993016639e401785bb0b4e16e42d980370e160ffc7278a411c3e0fa405a8a3113522174469863b016e02cc73c802f0b6616e42d385bb074e1cfc626897718aa264c0c78713010e0c3201bc3550e1628c451d89a9147a121c1608061061a09d4177803703de02ba08ec60b0c22141c2fb86950ea60d446eb8dcd1b9e1d04431811d0fbe132c02e435587520e9c19dc08708250c3651b870b146218ec42d8a3b1c5e28f424382c11bbe09d419d8a9f0ae20e2c270830d06090cee3808a3b186e23cc3858a311352002c17185d91aae25dc38785f3147a0b046d58dbd1762196437f8275015e195414e833b0682138430c852900da0f8c3a081e300ba028a186c29d1051021e51e8389010e08ba13aca310c760d52017cdab1ada3134005873f12ee31544c982e30bb2355c38785f314760d0c2fe8415186e23cc5188e2f07520e9c51e84871b7a377c09084b5125a104c01780431762196437f87ff11e237143058611046a1d041f18612846b04e425c859503df0a742704121947a28ec5178ddf1b5635b400582e30bb2355c4bb870f0be60d0c2fe8415186e23cc5188a3703de020c14e8c87176212e464880ef0fda1bfc36e40b3948228dc3858a310c76216c05a812111a60ffc28883e9101226dc4df80b30e561c8c2dc85b30832217c3aa849c816720245208a370e1628c431d885b016a048422e89a9074e018451780b3033728dc42483950ac902d651b80b5147e29041f48a3d03ee066c03a834d06ba28ec1d5864f071625ea0cdc06107fe29041f48a3d08420a3416e823508e2190409a876f0e1609fc0cd84870582168c4f688cd04da28bc03f81d90bc607444228a3a816b28fc05a8275146218ec51b870b10b62904186870b1462290442e83e9147a02d41a6834b1346121c019845f016628bc3c6430d90ba0fa451e84871cf226a413f80b5069a0d2c389825f1bbe268c1ff85f9147638bc6d58d6d189a002c39f897718aa264c17185d91aae1c3c2f983430bfa105407c8c3711e6387c72785bb190e324437f87ff11e203bc5d880e5133e1e5213aca2f0f1909b632081350ede16e42d98339073a0a6203fca41147a121c16080610b760b64492860d00f6026403f84f70ea908d60fb848704fe1bcc1fa81f304be06741cc823500ea0d341a587dd147508d621b87a312b1066e31d81af1352217442d825e826f07e44d340f9828e04dc40a858b0bc2231a077cdab1b7a1fb434a8db10a0e08f400c83e28167018413f83ff146e28c431d8a4107d228f4243870b10ba216c2fc8a3b0e262334070873f12ee313462a89930e1e30dc4798c8719221bfc4db89a904be38bc00582e30bb2355c2f98dab1c3e16ec14587d501de2ec434f87ed0e1626a46de8d57119a210c25e8ddf147618ec1608e4f0166066c06e80a281df0b041c480ef08260c3409e835881c30eac0ad82d081bb37341bf8dce816b29041f48a3d090e28dc2d188090e1628c442e83ff0c76216c01987a3136e26fc28883fd11ca377c1f48a3d14821c2c518885d0d0608d41368487146e168c404806107fe18ec42d85f900661e8c4db8e2f1352393c2dd88f70b7628dc42d8a41147a121c23e84950b4620243d182751476313439f8c3711e628c4005897718aa264c17185d91aae1c3c2f982c11b56387c13f806105d60b242bd84bd016a03743fc40b597621a7c32c86ff01c2175407c80b50d7e317c02e45d58c4621ac056804f0baa195247bc7131092267a341ca4107d228f42438a370b4620243858a3110ba0ffc31d885b00661e8c4db89bf0a220ff44728a310e7e25dc6268c5513261c3c61b88f307d2290451e8487146e168c31d870b10b6018413f83ff10ba17e451d87a31352097c34180ed0ff11a0e5d886590dfe202401989b70d3e11f424a82751c5e002c17185d91aae17cc1608dab1c3e16ec3f680b3153e267c03b84250d060c1437180270c1921ae51d83eb0f4e0e4419940e19476066c6ab8dbd0146038409187408fdb30dc64f8a37034a1fb40028c3711e628c4643827111221ae426540b39bbe202438589a90c76393c6ab8dbd108612f405980e09087377c4048e4f1086390448487c09087028c6e788330ac91fb64798c9f146e321c0d282711342224234fc147026e1a7c25c40e19476355c6de819b014637343a080e10f4e013a023c7c7008e21d20cdce3f1c820f8c49c819b0682013c1f587348bf318ec03a896f0bf10f4600b83d08ad3327c2b48a3681e7225407984d6880f355c20346dd9abe19b232cc89501ee135a203c4070dba) (q (ReplayFast.packedGroup 6 0x1ffc4788dc50c1602bc13f8a3700c2146452081f70842121c1608e1f0b760b644928ddf0c2201fc1758a9f05de0eac4bd865301360e2c270821b0e6220b40338203064e02fc0cf839880ff16ec16c8a410842121c70f870b0d3a0c2411a825b0156118c404807e81570f8c6eb80aa815f28bc2d380af153e25ec1c584e101aa20b2057c7011482108424382c11c3e36f434e8bb1015e377c02e829d0d2a13846d8848d1cf208f206ac29d0e1902ae73c844680a31ed42704039807228bc3c68039145e169c3858a310c7628ec520848705820ffc0288a9f125e25ec2f0838b09c21acc18240518e1600bc518863b10ba093c1ff827f00c2066a027cc87192100e6017870b14622174127863b1482121c1608a3b146e0ffc13f80610b76013c230834d01f200e4070892f12f61e1c3f081df028a007c25d40398b761c2c518863b005e118407c82db0a360e5c51b885b148226a451d827f08ae1f4c4d183fd069a217425984ad049e121c1608061015615242a18039041200443af80510896010c10683530406037c1ee83d90b1e04a410a403986ba0f5c09e838b007102ae0178a370e1628c431d885b148226a451d827f08ae1f4c23080f906960d344d1846710ba093c24382c107fe02ac16d851b0912290451b863d028a05042c881b702de1d940f084ba81570d74496841300a2010c414859306a605cc1c580ab0976035410181d30bc200141f784910ef1013e2dd870b005e28c431d8a41090e0b0451d83ff04fe01840278233153e24bc4bd855d0bc20e2c2708305053a03ac41484b902e60b6c25d851b03ca074c24487650dee224a119c02f0e1628c442e824f0c7628ec1ff827f00c2066a10ac1730bd5066e5208487058224bc4bd85e1071624f4059830f09160a7c1ac404f8e1621741278a370c76216c52089a9090e0b042318459101227b4466819b0fa603841068215059215ec25e82030082013c1f58398842b08540ff892d00a2010c101835301be249210ac8cd0e162174127863b146e056c168420d814e0fac056412b993e329c37087ee823b198c17c40b38582121c03d402f947e00bc1ff811d11a602cc44e8617104a03ec3b9876f0d6902ce520811d075202cc1f48a3d1476083451d802f148204744fb88d301660b743b487290e421c9c1f48a3d090e0b0413f8061025604d432082990a261dbc4bd855d0ee2161c28d85e307fa0e2c21c807b0f6e001422682030956029a095cddf14820fa451e8487058200bc39380610e1609fc1ff8a2f01660b7408e8a3b02560e9c31d89a910ba00b426c8255042a122a095c2d9124a3134005873f12ee31544c982e30bb2355c0ee8c3911e6225427685f31c5e0ea41d385031c3e393c2388647005a0d543ee84d9190e08d4042827908922404095838b12f504ae51e82671476077451782c11b56355c6de8857045e1d0444c829d00ca028c2cd86ab083a230c095839311221e1464e8379047108560d3836e823b02cc16e8a41084200bc39483e907fe047452083e9147a121c16080b308420c0410683e9016600bc394872707fe07ba08eca3b00ea22743b48a41147a121c16088db058615c408e880708e60e2c14c8233093a01ec0dd860c841b0d341ae83ab0c9e0e2c4bd41ef947a290424382c1006e0b6449281cb071625ea0e5ca41084228f424382c110ae01ec30640b3805e1c9c39487210a060fa451e8e1f14820ffc7278d5704fe1c2c0308a31186e18ec4d4885d03de234c1d383a901fa02dc2888a3b1ada122c4ad843712e625ec44080b303960d343c3871307560e5439a80a711cd072e73c8a3d12f62204360838b01ce377c1a189f71c5e313439f88f310ba121c6d58dbd001625dc62a899305c6176413f806106aa138424e8bb1053a217c32c84b909da17cc2fe84150c0618442fb875306a2375c6e288f10ffe1a9448087fb194e327435d820d042a200c1ca841d0ed61004099859b0eee072a0f7ca31005e1ca41f48a3d07fe04741f48a3d146200bc1ff8061147602d41f48a3d005e28c439483ff006d047603a8036816b268c1fe870b148226a431d8727090e0b0413f897b0aba1e1c4c2838b072a17844b5899d0dc60a3405686a306b20514182859100560a743068792816728c431d874b13761a644ad40379482121c385897b0aba261444084e10bc225ac354829d051a05142c8402f947e290405a83a9189a002c39f897718aa264c17185d91aae1c3c2f98c9f146e0fa451e82c11b56387c1ff8e4f1b7a09fc3858061005e077421082dd0a3200dc03a89a308d60d341ae8a3b1ada39e46ef83ab006a20841a185e30d920af45d885fd04b626a40e187eb082a180c61c88ad0e9e184426987ff0dbd00de13f802f146e018416e8519189a002c39f897718aa264c17185d91aae1c3c2f983e91b560ffc7278037026a1bcc31d8641199230e43b788ad11e61df420a867b1abe19b405980370de6313439f863b187223cc51b802f12ee31544c9867b0e1e332445681350c821dbc16e8a41016a234c1f48a3d090e0b0470f83ff1c9e09fc22e846d13da09b416c8925023a22741dd82d2823b09fc51b80610a3238bc626800b0e7e25dc62a899305c617646ab870f0be628f424382c11b5636f451d85e304b6377c0518e3f113202c403685a0816739e446d8dbd1c5e36ac70f86951b62) (ReplayFast.packedGroup 6 0x2182077ca3d090e034a055c00b005e1a0437786730e1624645218a41074228f424387d714760bb420882c112f60e2c0698789069a0d2c3c687870746077c0a04095994e011a005c8fb001600bc33f86ef13222564225850f0412234c49785e11c5e19cc39f8c4d12ee31544c986f1199222f438788ad0d02327c51b827f00c2355c3be8d57145e387c52089910ee6393c73c8a43189a28fc6ef82b712f6227403a8a3d1b560e2c24382c1051a204c20a849d016636f449e80ad01be18343f881e3117e321c0278d6b0aee1ffc25888f1060a02541c489710c19025611e803d176236c45188c3709ce1d3c055404f945e0d64194832505d60c1427181ff01362512005ca3b005e1a0452186ef0cfe28fc47d892f12f617841c58887147a002c02788d308960a344098a41041204fc1e083c306ba00da027c00b005e23ec51f897b110e0e2c3398a3704fe01843778959086e1dec0ad8159110628ec1a18d6d0de2332439f8977189a31544c9870f115a355c3ff8dab11e228f445e869711fa377c72786811cf2290c5208e1f0e62096c3028611009e08241ae80b3012a183a027c67d0cfe28fc4bd8673146e076c03084010fee16e43b88587145e144c28d84390f6e00140c182030b1202644fc806f09ed00de0e58370801728ec01788fb068635b43788cc90e7e25dc6268c55132619cc38788ad1aae1ffc51f897b110e36ac4788a3d117a1a5c47e86ef125e17846ef8e2f1c9e1a0473c8a43146230dc4798a411c3e0b04243800b11a602b46de823d1b6215a434a400b801600bc3778a3f125e28c470f8c4d0e7e30dc4798a3b11f60d0c6b686f1199225dc62a89930ce61c3c4568d570ffe25ec4438dab11e228f445e869711fa22041c585e10aba377c7178e4f0d0239e45218c9f146e1c2c4ac81d301de082409980370e461b040278128806f28f452084870282118425a822f010e0a7411a80370b3503be377867d0cfe28fc4ac81d31462387c626873f186e23cc51d83431ada1bc4664897718aa264c339870f115a355c3ff88f1117a1a5c47e897b1bbe38bc72786811cf2327c51b84010fee16e42c385130a36147421c873b0f6e169408f812f0cd2109c44a8128801728fc017867f12f6221c51e868114861bbc4978a41090e0b0433981db0e16002c469844b0f461f8407c81330f1a1e1c0a281df01f6162a005c70b005e19cc51b8a3f12f6221c51e868114861bbc4978a41090e36f447d8e1f14760d0c6b686f119921cfc4bb8c4d18aa264c38788ad1aae1ffc6d588f1117a1a5c47e838b0bc215746ef8e2f1c9e39e413f806112b210dc0058209026604c41d484b506ba021c1178bb1046a0a7423a80ee82632904521828d09c6238a005c6ef0cfa19fc51f895903a624bc5188e1f189a1cfc61b88f312d628ec1a1897b1bbe35b47178e4f0de233243408e790ce625dc62a899305c6002c20087f70b7215bc2c385130a36147421c873b0f6e1694098811f025e19a421382f90555050607c828d097605144c0412992ae329c6d880470d2903ee0b884ba81af26641b840d591461eb205ac665146102be4c8844b12c900be47d802e814b223443d404d9486121c46b403987ea160201bc173097500be0178921147d00be02680390e5200bc1ff8a3f11b6257c403829908e208ec1278a3f12f60e2c4af88db100e0a6418e8a3d00ea26444a9848b1482204c01b80b3093a050c06f81bb0405013651f804d05ba00e43b48a3b0e4e1ca4390827f13ee0fa405281350c820a64289844b0ede1dc42c3855d0a360ff421c82e1089a126c1d88916814b00bc51f847100721c9c5178a4108420ffc1f48a3d058200b4057872903de029421b848a814b00bc520842100720fa451e82c10e4e28bc238802d015e12cc25682dd04fe01840528398815f2904243846106020d72052ca41101e0e2c4bd404d947600bc51f8a3108ca12cc256824f0c76290401c87290e421c9c1ff827f00c20fa451e898512f6157416085e112d60e2c4408a4f048602bc469846106aa0ea424582d1033610dc052804d147e25ec1c589850bc2290451e848705821c2c4d4863b145e056c1088155072a0e443c3803703360dc403d848b153e0c9c0888101060a0a8405f404d953e0bbc1cc815f060a058c018804c815f28fc39480b5006d0136026804480ff1ec41b84039946e00e403f8a3e8157357c203407f94820ffc18e8a3d090e14dc03a89910e16236c1e982c3100e1dbc14c858101f6122c0a78316807300e451e82d480730b5451f8e2f1ada3134005873f12ee31544c982e30bb2355c38785f314760d0c2fe8dab082a29041608e1f146e00bc1ff8e4f1b7a09fc38580610072077416e842103ee146403f846713460d341ae8ddf1cf2178c1d580350c9e1b2412d8c87057a035c1fa87571352180c3f584e70cf622b461c8611099a262a03fc27f007228dc030802f05ba14640ee8d6d189a002c39f897718aa264c17185d91aae1c3c2f98a3b068617f46d584151482121c16083ff1c9e36f4385807f04fe28dc16e8a4103ee121c51d83ff0e1618ec055802f0e16217425984ad148226a451b81f705ba28ec13f80610b7602bc193897b07320e2c40740af80c209fc1ff8a3b0c760b740cd40ab945e169c05583ab125e25ec043865100a102ae030819a80ff30e447988950256))))) (q (q (q (ReplayFast.packedGroup 6 0x32d409585c10dca149a0bbc8870e8505c624a828a82df24142ee85da82d30b0436b412182aa069202cc0590311025631c875c801f0eb4007404f87da315409084e7009e0252057c63b12ea02ba0b1c2a909a50586100865d0eb9057e1118358823f1ae43ef811e82ab2f6c2f28bd8829f19f43208470828718ec4b9892e828328fc2a68887038e1d62094cd6b147607e4094413f8d2210dc4ac41339ac235d4191413189d60aba095ccb50f5632ca094c8f109d61b72090c59f05fd047e3ec81e28127024c2a982888237238451d4111807e0e24160869d01f72a7c41640f3809e329a075c9f70abe1212070ca31186e1ae441540df889221d2055c9971161028e2df8db0812728dc4fb81aa812338fc1db8899076a01ea037c16102d1005647d801480ab327c3e4404f89ae1ba444a404b978a092451787010fb625dc387802f03ba28c461b84d70dfd01160fb884903fd009e37a8958802b005451f8a430d02248200ac045147e0054013880b100e0a62013c8db004d005600a800b0605012631d8302802b005425b8027147e227403a81ac804f002c013804911aa28da024c027002a28ec1768a3b086228fc005870b00c2012c46a8583060602440ed867f026a065c4aa894f05320a9c200877102ba0e54450891300aa28bc4fc806f107d009e00a8a3b096e06442058a40802b28fc049800b147e012c030802704d601243ac8395145e04d40998a410606046c00a840e804f013c013409394861a04490408b919e1fda027ca3d147e01d44c8800b0096018444e87730586236c4bd8401100e29041c58209026a143c11f8487058202cc24e83030916254c4498a2f146e0fd418b85a3015a24f43068281049e013c2bb8349060a00ac01888270855012651f826b110e16a426e813308f500be44a812a804f002c51f804b00c201140248027005e2902024ca3713ee1da4477823f07ea03fc4678771100e161c2b2840d072a144c102851b108e10e40c082e0808b28fc44387f50ae500be51e800b0096024451d806103ee00bc385834d06960d741d581770412193c364838b07ea1db4045402f9476002c51f804b005e01244508531071612740e58061080204d40224049947a0b04243842103ee28ec005870b145e0124109867f0a860eac2c184790d3a00b416c84b50b260e2c49e4049805e28f416084871476002c51f804b00c225ec1c5873100f612740e588d300920112048ca3f04f60a1c1818a2f026a25a2045c7f70b05011651e8303091605e413384b3086e03ea017ca3d0582121c51d802f001628fc025870b008a2284298838b0e6201ec24e808a808b28f42438a3b005e168c1d381f70016012c3858061145e0114109867f009a0eac0bb8583006a1d7a022ca3d090e28ec01785a311a60b0451f800b0e1601844bd838b0e6201ec24e80490089022e0308401026a0112025c67d0c8223e2024c13502fe0a6428985190b0e146c1018439000a1eda022c4870b460c0c42d848b02f2099c0ea87fb086e080c24a82e8804f28f451d8a3f00160184518883110e618ec181827b07ea24bc4bd85e10716290424382c10092093c051834d0f1a1e1c2308457072a02b43ea83590e7a024418282ef0f2603ac013808b008a012c04940a3801628fc518863b0606012412784b3095a28f432d867d125e290416084871c3e25ec1c5896b0bc2157413d8c370e4a14ec4188c9f147600bc73c8dab068635b47278ddf1aae38bc385806100f60da424e829d01461c044508009080204cc2848c4d03362a7c18280eb10522ec436584330ba2125c2d582ff0fb6217c4f384af178a1c3c07986ff100617a42f9877d0ffe1dac20a88f1094e255c35c8db100ba1a52051c97b071628c431d892f1482127451e82c1090e0da403d85e107ea09ec0308a2f01220e9c1d4848b015610dc0cd806510922a7c0888391060a0de405f81010541024652082c1090e018439e860d153e0c14018802706420e62024ca3d146228fc31d800b125e2904160848712f60e2c2f0830307ea09ec4398a3b005e0184051834d06961e343c38713072a097c20786ab0dc60394024892f0bc209ec469857f01c20b440158119120d012639e82ef153e0c1401580450c1a01243c980910309028e51e8a31147e18ec005865b0cfa24bc52082c1090e387c4bd838b12d6157418183f5186e1c9429d8831193e21cc73c8dab1b7a28ec7278ddf1aae38bc385806108e60da41d383a906aa122c14e8bb10972263c62682ff068e0b8c38785d90be602ac6438c910dfe037c38088a1080204cc2cd86cb092e16ac07380a3178a09c206fce2f178e0482055c63b147a0eac389819a805f28f451f800b0e1601841e586811012233447c858308f229041d2813503260fd451881f7058214642f1802f0426148433787dd07560b6404e8687074e0ac421d883d124900be1fa864108020a6433a8395000221243ee400b91f6002c05582b6801702ac005802f0d0219cc51b867d03b609fc0308a3f113a25ec3c385650ede143c201811f02fa146406f411f805e1bbc385800b0cfa28fc055889d0aca1dbc09984030a1e25ec3408a430f0e19cc51e8a3703b609fc03088510b16152c06f40fb901e0e6206fc38b147a290c52083a1090e0b0403180b309c2127407788130b6a01941fc840501be019c08840f9838a) (ReplayFast.packedGroup 6 0x3c517868d146228f42438389058228e4050800d03160d7402d83a705d602bc0c9892e815f25d4366893c814328fc51d889d014220342b240a1947e28f41c4800f145e1a345188a39050203140f7849d0166028451d8991032603040e640a181da095a04bc7a70c19014e51d8773113a28bc4fb8443097a014c40f811301b608dc19a8202811f37346e7837706fe098a014c271005238fa01dce1f0075003e51f800f0fea2102044ca41090e1cf2014c23b0c22370411e8351102e188413882351c820a6c49c82230ad60982007ca41147a003c518802911f60442014c185147d003e014800f0ce900a60078681147e20243848a3d148200a4299808f1476025c52081e114820bb420884e5145e017c51e82c1071202b439e863b06be022401c8272812f025c0078a3f0d02202431d88cd0daa14444df89bb09fa0dd42b24097924226a451b86570f9a0362047c809147a2904340853305820e2444e896f03c210441ea80ad0b5a25fc39e808906ce1b1c48a405b801a28f41ae833a8053003c1128029012e1a0451f87090cae28bc02f84311012016c3b085250ea202641e2809b011d025e51f800f146e25d41228681101218ec46687af12ca263c27e81a107ed023e17b80c880e702743f24029801e28ec161400f948228fc51e8097001e01cc2088169011e290c1d084870fae0b041c48709014212dc05789a31016201c06980870166127432e82f1080a0fe40ff860d098a056c01440af91421592050ca3d148222843fe8786805309fc014408f906a28da039ca3f001e228440840498ee6266a007ca431482025c1d08a3d090e1c24517800f00be23ec1c4841105820a5c3eb80c305da0464069873d06be0d341a5835d011220e404780a106ce115c040807304de19cc10c403b847e1b0c252822304da0a6a007ca3f147622743c38a2f02a20a1c5218a3d010628fc51d889d0ee6290404b83a1090e168c01d8a2f009228ec5208a3d1486121c51f8097074205441e985a3096e0a1c041889d0e12003c51e8089032a0ae43968570801f02bc15c800f031102be51e8049011228ec5218a41090e28fc44e872d0ae100ee1c4841105821f5c24e80b3127a18341b184050076056c2e384b1036d012651d8097148605445208a3d090e0e842d18a3f145e0f4c143808302960122007c209015e07fc0a2800e815f28ec44e8773041218e40ff897b02b607dc0df81b6809328ec5218a41090e0e842d184b70ee61c2431d807d13220fcc057897505520fec030873303b6113c0538049065e247c48689f9040622cc2c4414b947a29040be818d080a0fc40ca82b90c8a1d2405683cd017a0b2c167814d0295054651f8a3b113a1dcc5218a41012e0e8451e8a3713ee0a8440684111026264443b815085430a8404b8a43096e28dc33982a8854328fc51d889d1486290404b8a3d090e018c1c482c100f60a82155c6e90dd506260c485648543290451e8487052e028415042a98e122172150ca41074228f4243838908220b0424e808706c61834349834906210a7e111829a84e308ec6e08611047a09c20f7ca3d071208ba04bca3f012e22843c38a41147a28fc11283890c76290c24e80b3010e07340f785e1125d025e51f8a41147a290c2438709145e0e241608097011202cc0898367101a0a840398a3b00be09bc3398a37050e1d441ca8564812f28fc5218097146e0a7c40682a11476036214fca2f012e28dc5218a3d010628fc11283890c76290424e81cd03de1784497426f8c7626a4137841c84f304f420940d9945e017c1438a3d0106290411282c1071218ec243892f0d9a09e40f7873d06ce2a7c18280cf01b2267c15941ef94820b041c48487053d073652082c10712121c51d8773132222742bb88ff12a602b430684b112e1025e51e8a3f044a18ec52181ef069a0a8451d80970bc224ba04bca3d14820444517805f0e1219cc4d482c1071218ec24382790e7a0a340568a9f0756051418282a3011e025c01d860d04060d9c002829d01b21644462868b064219ac0e641ef948228f411282c1071218ec243822f093a021c14e81ef125e1b3414f41ef8ce618ec3848a3b0ee6264444e81ef112605242bb8143028a1b442c842a1913a1e1a14fc2790c1a0a2e01d8341060909e616083a9096a0eac3b3427384e60d9a13ac7bd0ae9071612486e9038909ce039826f021909c630d835110f109be21d827f0a7109b61e3826b9c5e1882130c717094a388c361425f9c4608fa12dc61d1c89095619b8e38849f1d4c30f423f8ea638e211ecdc71bb108ee6e28606847314ec2ec42359cf21892119ce790b89088e73c85c2834315940d08572842b0a7429640ab819602aa108c317148508363c28a32827f24ec09f416d8b0e080200fc16d003d08161378a38816702cc51e41ef8e521eea0f2c569146907861d087e283bf1fcc51c414f829e28e209bc3cf148100460e98522801b00340084129826e04a20e9c2ff09ad045608f874e80a728bc08a80530979071e1ca82b2812728dc4fb8092838b09cc452411d85f2198408e407d80fa28ea0dbc38d063215da0d6c27f04f60c0a0d5c359067a02241be41a5946213ec338419b88a6200a0cbca3f11421904321876f0ac906264038978824f28bc02981270875061651d801500f906062778a4082ff313446084d31966)) (q (ReplayFast.packedGroup 6 0x1c4c13c84b5015e056c22b80710c1a0d641b380c50609021e51e8a4105820e24243808701661d2425a860c818f003c51c805b03e6061c5188a3f018e202c4038285125d031e0148a3f11421592062c0cf01d2095a052c00f1472016c0f98187146200a451f8975125e18fc31b80a48187003c51c805b03e6061c5188029007e28fc45080fd0142030c00680c510161592061c51f00a618fc3b7405b946200a401f800f147228fc4508a370ac227dc06f800d00b612dc0508a41018a084c40586770a7e05d424782150512081c00180c2818b28f452082c1090e0e241428787125e021c24e80b30d9a12d449e860d153e25c2061ca3d0712121c16081ef066a0d9c1a5838104f2080a050c8071281016e0078a39007e00340148a370ac228c451e8a3f1142028406280c701b22904061805b01b61c1c404827f01a5036e24387388143003c51c803f001a28c451b8a3d147e00a452084870186016c38389510502036c404880d010e1ce202dca3d090e003c51c803f001a28fc0c8818b01420d7402d83a708e5030e51e8a3701fa27dc2b08a3f03b607ec0fe84d905120d7400080c281bf28c451b80fd0052003c51c8a3f1142037c25b80530c7e1dbc28f40df947a28fc51889750052228407280d90a3e1d8c4058807050a24bc52080df00c503960078a39147a28fc518897501c628dc0148a41090e037c38389510502036c4058809100e203414280630f46256a06fc03f001e28e451b89f7005215840ed8289001a07f40fd8a3d090e25d451f80fd13ee158425a84d906ba000415c874901be0a14376892f08a60bdc164880281c706440c9892e81bf2284405851e81b300a451b8561001e28e40638a79018a28fc45089a30696034c389827f1175030e51e82b90756036414280c307ce12fc22882c881b30bac51e82b500020e242b0849d03de0e9c14e82c90186036440140db946e158445080d281b31bb422940d3946e27dc1d984e8809322444d0898c807f00fc0148a3b115228fc3fa8564807f00a451d88a9001e28e451e8389009228dc13d81f301b228c40bc8265007e099c38384b30f0e034c52040d9801e28e40248a3703e6061c51d802911be26441e9844b0f81012651d8a3f0052237c3b98991009227dc075880702d5034e518880f0381030e405855a815f28e40c581fb0e0d025e442871b0a9d014e4ba8930805300a451f8052811f271446686850b39014e3fa833e805300a40078a39096e0644029840b1481020e4aa894f1225014e0078a39005228bc06284b70d4207f414081990106014c520408394820e8451e848701860e241b187d706ba03ba029ca3b0ee600a40078a39145e031451e8281096e1a8451f889d03220ef451b89f701d6121c12b868d146203f44c8897500a605244d188070ede0a14104873302ce13641c282b90ab2066c3a440299482003c517868d010628c451f802912de28e4062828104ae28ec02f8809011d020e0078a2f0d1a28c4014896f147628e404b8a3d0106233424381930316063c389835d096a0ae41c483ab015e256a04bca2f001e1a345188a3f005225bc51d805f13da202451e848714720a040628a370cf21f2c050827704ae1c7c1c482c1001a025c51780c508de07ec0fe846d09b214bc1d58854812f1c1c259846308ce07bc3a2807b0a5e0a74159841d0a020e541c8809d07360b04243845306fe000c04b40a190121f2c4b78a3b147a121c0078a390326062c0c7835d010e0e2416083ab096a02bc357408f81ca071c2b2407386e60de4526405393ee28ec03e87731322018402980e3097900ee4268803072a01ca014c029001e28e4050800d145e28f4069868d146203141408257085212cc06c835d02b6377c6de8ccb178e30dc12489770df2321c0f888ad1c5e0d0c02f8e4f1b5601d46b680df1b562f1c4bb800f145e1a3461b82490df2332c51c8281018a034c12b8c8708ee07c44568a3f0142017c717802903e61c142148a310966036451e8083069609e4006835d02b612d431e814500ea1a5c20a80b91c3e20346ef8dbd0e3e393c4ba8779189a0a9c0e788f3085a069404786030c2200ec002835f04060acc0f5839504ea158a01dcd6d1c3e321c6d586090ed2327c0f281f9134e1a9c1a8803b102e388c3108717046a370414d8db104461b6425285bd01b6391a06fcd570ffe23c470f8dab12ee092437c8ccb1472321c23b8697082a08ec3088c91147a313415388f3085a023c35383510076205c71186210e2e08d46e0829b1b62088c34a84a501be0f4472340db9122005c1f140d9945e28f4041800d00be0b041c484870502031424e862f0a5e03d4159841d0722083c131842d054d00a60078a39145e0a0406280d304ae09a413b80a11c5e003402f8a3d0712121c51f868d146e27dc06c880d06960d341ae8ddf09b209e425a8dbd0e0e12cc06d80ed1b56003c6658bc7186e09244bb86f9190e07c44568477192223d42fa84151ada07e44d38e4f005228dc4fb800f147209a4517805f147a0b045188281018a25d40898a37086e1da43bc411389c60f3409b841b05f6045c17e84bc80531a546d88e1f0051036651e82c10712121c51780c5093a021c059862f0a5e03d4159841d0726036404f40ed947a0b041c481aa81b728bc3b984a3097a036c19a835e81b31264054849e81a7) (q (ReplayFast.packedGroup 6 0x332c518817904ce008412c8a4103ee009451b8a3f003628c45198a4103ee031c51c817900c2030c016835d04a100967178025005a1fa40e04025946e121c6de8ddf146207dc21082c117620fb461c82ff117a355c38788ad0efa07741a18a2f0fb6232c02a802507060e3c2a889a30ff61e8c2d18493092a188c1d381d7149a10fc45781ff085a01a4033824106da0ee470f862b045202c41b28d6c818728bc33a406f82fe06ac2de4061947228dc51f801b1aae28cc64f80c719962ec41f68a3b1ad6264444e877302360524030871912de098425984ad01b2159403a87c112be15c46ef8dab100e31344698a411c3e1de46de838f050a00fc10889670582121c2f087e1093a02cc38788bd13f228bc5e380ad028a01c430687f1096222b464388bf02f617f415187ff009e139c61b806f02ca1af4069824f01860be4353861102620d441094261947e28ec0308a39146e006c0f980c71482121c035c99100ea1e8c3e04061947e28ec03e80611ad6006c6ab8a37147228cc13d8c9f018e332c5d883ed146230e40ee817905fe1c3c45e88ad0efa1ffc06c8ddf010e36ac6268519068e015435e86dd046a29040358421058238bc6d58a3b00ea22744c887730292046c3bf817b01660f8c3f882191c3d01ae5178bc701a604941a8834f042604c464380c2804b121c035802506ba04240e0406b80d6193c471425f8f8e08a2111c5ef036606d4183420b902e082c10a82230535030e64f8a371762030a0a8ca3b0686355c5d883ed0e1e22b46b687ff117a1df447881eb0c22327c1a380550d7a22240928dc106a208c438b8151018a1c7212bca41084218c40d8828c84ab0e3c298422781aa07ac10c86111b56186c27c822684a328e40168421058209f413381f30fd20e7c010897b0756124c24a833d1291093e0f0890f0dba37346e787910d6e0152124c3511b820c7c123c717042507162698717103a07146e042139c3e08c200ecc9f146e2ec401f8055003a013a0b1ca330502032c3cf871302b602e448940c7947a22d2014c0c704d6084c014823b1c5e096a072c887031218b2069ca3b1762034c0b1888880232ec41f682ff0df208e41df85fd121e18440f888ad0ffe23c435383510462205c38b826b1b82082c444829b0d7a088c3e3821501ca0042122c351048908c612f826b041608c414d42458e2e0912069cd6b01a5091670f825f04d6082c18a8231844600a471786b084531ffc35e80d503d608a43088dab0c3613e4118423f86a204c440b86b11c8608f2114c889046a0494114423d8c4200a411e421981aa222411a81250431079e06a8169024a0d4440b821503ce3704308861b03de0c541068e4302a21ac20efca390c76077a079c18501e508f610681ef053508ee0f7820d062908d66de81e68453184430d8228846728fc43f86dd01aa36ac35e8887107635b208ac3ed030a1be411c81cd0be622b43be890f03c237346e787910dba21a408a42198c220d4410c42278d4e082c1a882270535086640b824f0432085414f42318d4e08a61058351062a089e40b8215044503b61ca889d01d900fe1f6803f146500a672480288433391c11942159c8e00a2109ce230c4d083672785148417393c11a41ef9c9e13420f5c8fd0475079e2ff823a83c3105411d41d391fa180a0e7c8fd0c0907360e984ec838f225427641c58b7e36ca0b4c8a31b65041e0b48a3081bb041c517400781ba001a0d2c1a5147d07064768a4281eb03d451c41bf931a28ca04bc973012d06de0c28c4d09ce175c51984490dd2004209dca3f0332178a061c0c3027606ae09584f4834b22742b241a194820b042438421030200b41ae419b848e28fa0ccca3f111a09420cac00b1465030e6b584d309be030a0c6c89d0df906262788666830b07145194059819a0162057ca37193a140c1574049946631340c24005815e0014024401d803a1ae427a4187844e08c41064123989a28cc5178701024506160ee8986820f28cc143820b020d04865e38c9f17620d1c6438891146e048419541758a9a2162067cbc7145e005c06741698b32010c21383e30a920764464859682cf074c653415f80aa1af20aacbb1068e077466586e10b79046608c8a2e82a31c5c4a38130829b28f426d88710af1052e1b787c0826728c44ba895a826317b4427412585ce08f2070c4a712660382091cbb1178a036c4c640e19136129a057cc371762038405741198b9e143208bc9750ef1044e51e8c5f18c21e5c03881e70f3a1272088ca3f11420aea02bc0df11320d0401e805681eb1c4431d853481bf38fc72083db11320f8409180de81d712dc07540bf947a02fc52040ef80ca019c08340bf817e0afc1b840ed8e6a02ec28b40eb87421e6a074c293047103963c787c481bf049452640db9762265206cca3f0fea236a069c1331b61033e45f84cc818f389412a40c5917e05543a040c39ad628ec09882e4815f132c27940a585ea096a011c02306b9021e51f880911b50036006801b147d01ce1608a408037290c40488cd003501c662f8c610f2e078c0f3807280b71cbc4538852807f0aac17f40299c9e1292006c0290f520032007c22902bd0036520800d005200fc51e8a3f0222228415d400d947a00fc0078a3900b609ec0f980c31482121c052800d07120b0406386cd0516021c1a5834d06ba) (ReplayFast.packedGroup 6 0x28dc437878f0f22332c5d883ed189a00fc38788ad1aae1ffc45e877d00c2000c0108ddf068628cc64f88cb178e139c0278dbd0d7a074c06a86a706a20c7c10987171b8205a42e085bd190e06fa007ca3706b20564007821c804b121c1608a3903e610840fb80ad051a0d640d781b104ba0c2c175879e800728cc0308043004228fc00d80c71482121c1608a390032377c25684b3068628dc0f98d57193e332c5d883ed1012119c2318459010e19d46b68bc7189a00fc717870f117a22b42fe87ff0006118c02f82c1146e09ec0bc8421051a068c0d8839900ee0c4a001cc37068e000c51f808f0041000e0128dbd0006007435e40039b56387c6b68d57176203544448235024a18441a888171b82000c20d80911c7e39043e2889911d624e4082801705f2134c38b881d008d02461a888170c422ec411f82150b8207bc14d820d1c861ac438b8dcd018a01c426940039c3e0d4440b8dab1ada121c1608d571762204c05680910006005c45f84d3103a04c42e4823f0d62390411e8939127e096a048cdab1762080c44c83dd07b208fc35f81130f15011e35885c9014a08f2021c0211482377c0308343146e355c64f8ccb17620fb45178bc50e02232c0c2870f115a19d40218c370fb6059c02382331c3e31340378d6d1c5e01a2037c95f12da112c4a6406997620fb40c2870f115a21fc45e877d1b56327c35e8889046a013410c81250c2204141a883e30462005c3c58130809b36ac6de80488087031c51b8a39146628fc00d8a41004228bc33a8ccb17620fb45e28701030a22f46ab870f115a1df44658dab0582377c0308343193e05e47178e1f009a3134021804f10fe25346b686bd04320f8c0828dbd0091013621082c111a60a3412a81b101f6095a024c8f103d618444448219024a370402687c4808704ec09f880710160a12010c0c7148228e451f801b0032377c25684b300c2355c51b8a3304f6327c6658bb107da28c461c81dd02f207dc17f870f117a22b43be802100be00b41ae8043189a0d1c02a887f1c3e321c02480691aae1af426a8d6d0b7a03640c383830e6212741b9822a80d301a46d587f5108101a67178dbd00d101ae64f886f0f8e321c3444069868623c40f58611111208640928dc100ae01361a88791048d010e51b8a3f003629045198a3103ee031c51c8061004200b41ae8ccb17620fb461c82ff117a355c38788ad0efa10840ee8487058200646ef84ad09660d0c0f98c9f08c6116404386751ada2f1c3ad87ff1b5623c46de81eb1c3e02b43088c87004a015c6268049024238bc35e8889024a08fc03785c0804b28dc04c84c90b4100866658bb107da30e417f88bd1aae1c3c456877d148228c451981dd147e006c0638ddf00c20d0c64f8a2f178a1f6c38088cb00aa36ac43f86dd0cea38bc70f8c4d09a613540518235043204943088351042604c440e80750efe1cc424e80910395006651c8a37147e006c0f98a33018e010c21487cf0316063c46c80190a8235b200ccccb17620fb451b8a39146609ec51f801b03e6010c12c8c3705fe22f46ab870f115a1df40108a410852062c063818f06ba07046de8e2f00c20d0c64f8025010a377c64386891c3e00640588dab0fea232c40c83950ac9006600c88051132097a012cccb17620fb451b8a39146609ec51f801b03e6010c12c8c3705fe1c3c4568d570ffe22f43be8021148236f4717802500c20d0c64f8a2f178a1f6c38080f3008e1af406a81eb1c3e377c46586111b5601aa021ca37018e28e40108a4100d20334065804d008601d46b640439c3e332c5d883ed146e28fc00d8a411466031c0108a3900d2032c06681c103ee30dc17f88bd1aae1c3c456877d193e12d4643868903e611fc02689a3027a01840b8805f1bbe36f471782c1004a1c641a1827b016236ac44388cb012e05d4493835709422f1c0218395113e23a40b7835904520c140f2841b083e1afc18d40b18ffe387c47881eb0c2201ac3e38cb3196a04ac43786e50ad61f1435380738c360d44105406b9c3e1b7411486bd1c7e3904444893907ca04946e0856b048901a66658bb107da28bc3808bc5030a22f46ab870f115a1df40638021148228e451b8a3f003607cc4658dab1bbe121c6de8e2f004a01841a18a33193e01ac16085ef036a06cc034838f12f501ae61b87db02ce093c02386dd00d635b435e8889024a0d4418f8e1f0dba1af411488891c7e39040928dc112720f941a8856b048d01a641b8222804300940308a3f003628dc51c8a3304f6031c466880900e62904243806900be0084214818b031e1f042b2894b01c610dc450881902161b8c2f084b5075602b4076402180c228e40638a3f003601a46ef8a33146e017c012896f1ada355c6658bb107da008461b82ff0e1e22b43ff8343117a17f452088cd193e03340658dbd0cea2f1c0478dab11e207843e0897b129610dc1c78c4d068e38bc00e86bd111204946e08351063e387c40b862100260d7405983ab06860ccc05d83411132078c058401384f6062c0ad84e3002502c65d881e7042a207411d84d31c8603143df408f910e06243b6808e80d328bc33a40219482031c012807300c228e451b8a3f003607cc519827b02f2099c01085ef036a06cc0fb80c3005a1fa41ae839f0756188c185402580c228e451b8a3f003607cc519827b018e)))) (q (q (ReplayFast.packedGroup 6 0x30dc1a387191c5e290424382c107da00fc37c82390a06332c4a98117112625ec6ab8145077e162c0a3801700ea1e343c38dbd1ada2f1c44f85fd190e047448781f1008e22b43e3805a802f2ec41f68c4d007e1be411c8ccb077e28fc1c788cd11a636ac00184f10e32006c0638a41090e0b0470f89f70032009427080b306e22f1c14e860d0b36321c6de8017117e033c0f8832b09aa22b42fa887f009208642ac81531c82240c4014057947e006c0638a41090e000c3b4802b14620a1438c862d09e20b0402a88d306a6233414880e5186e31344fb8019199628ec46f87730a162f1c43b82f9147635ac6d58a41090e0b045d883ed007e1be411c807512a6030412a80ad1aae02cc1b8834509ea0efc30685fd039a36f400b890f115a1d3c02d4055805628c43e0403d947207f40658252805728fc00d80c71482121c16080030ed210840c0803d11a6112c104835d006e031c52082c1147e006c243803d11a610840c080030ed2112c104835d147601f408d81351482108424382c1031a095449780b300560dc201bc97b0332221c1c78036807b031c51f801b0032000c3b4850300c2015c0638003147e00643b48a3314820b04210801b090e018451c802d0342377c02f8343030205e40ee82671c5e387c5d883ed189a00fc37c8239050227dc2818ccb1002202433c8087129636ac3e085651ada30e44508347178e24a40e38dbd007a22b4196869700d21dd43b5883300aa373c0658819121e32740498611190e0554265832b015e222c09481690d4e08fa02bc06b0f8229045198a3904ce0b042438421030200b43ba805503fa032c0d0808505021fa42598057190e387c62687731ada332c5d883ed007e1be40f888ad03ba30e41a387a50f8e07e41a184770bfa01e43fa882f1b5636f46e7890f00b501e661c8ddf068638bc2b28841072a22846d58819043232740aa888a80d728cc02f8a39034229040bc8267050227dc24382c112f6221c1c780b300d328cc489815d12f60a9c0e8838f086a035a030ca3b00fa20940ab895880b7377c4bd8199110e355c6d586bd02522224353824880ab12d41d5835d0f41011e5d88c4d007e06dc07b87a4800b31345d88c37068e0014519403d946210843e288990a921b4c01e81d903761c7c0de4043910e249c14185b10889009638c84c109e216ac010401980862ec45e28a2f0e02000c51f80250ed202843168a33189a036c00c83ed030a1be411c8ccb115a0cb44b686971ada237c1a184f1050a03946de8e1f14821c642b088a1003627dc02d82550f0e24bc24e80b3045e25d44b9896b053a355c2cd86cb0ffe38bc2e685d302de217c08f86a910061dac6ef84a701c2089c30a86010ada1af43268c370e9d010e5178674804b36f40638a41147e006c5188e1f145e1c045e28bb107da061437c8c39039a08e466588ad065a000c3b48a39004a010c1a180471ada1a5c7178a33189a05e40ee874f03f2377c08888cb1aae36ac35e8049043204142e683e3020e0e3c398405191420d344d1835d02221552023ca2f0ac222844fb87730f861dfc08c807510061274059837b08a608dc10181990e61010e0508421090e0b044508a3b11be26443e1877f00ea112c10089630d261274059861700571ecc0bd860c804b28bc33a402180a2166200cc3ed030a1be40e386e90399003e1d580ec800706645198a37018e332c51c8bb107da355c51f801b03e601841a180191bbe290424380210086000c626803f1c5e1c3c45e88ad0efa003c4d1834b08ae01d46de8d6d0ffe009470f81a1186e0d1c0158a3f110e25ea015cdab049e23c430881e50121009651b827b013216843a3808100f21e7c3c985510fa5003e6658bb107da313401f88bd1aae1c3c456877d1472031c51f801b00c2010c717800300421c645208487058200646ef84ad09660d0c51b81f31466387c0238025186e0d1c03488d3119e0ebc6de8493001e0364035400f9b56044c12780550c2221fc36e80911ada257c0378255050a12744a9805f095a12cc51b81f304f6003c146814501120c14151860d064a0ca4356802b041e043a034cc4d1762031c5198a3f0036018400c8a410042010c0238025186e0d1c70f8ccb07da00fc45e8d570e1e22b43be8a391c5e000c38c8ddf095a12cc1a1894d1ada1ffc0358dab011e04b4097854900d22f1c32f84a70aae22041c7888f093a01c443480550afa1af436d82190d82263c3e040699996031c5198d57147e006c03083431bbe290401080031762313401f80431c5e0fb445e870f115a1df470f8047004a30dc1a38d6d0ffe01ac047812d025e132c6d588f1003a01a2048cdab0d7a023c444812d020a04946e082f906a2091a047c11f02be0132007c359001e1154056406b99962ec41f68c4d007e1c3c4568d571ada1ffc0638a33147e006c0308019148200840218047004a30dc1a38e1f117a1df451c8e2f0006377c25684b30686327c27c88cb178e00746de86bd03a6035411386110d4e38fc1ed889906a223ac00b81c50425009602f8a37147209ec0bc81f7004a234c1d3879f0906069c0a540479762313401f8a3f00362904665804701b202cc12a40479ada01ac6658bb107da313401f870f115a355c43f822d1c3e22f43be80611c5e000c5208ddf0686011c35e804c809f0e544508818808f) (q (ReplayFast.packedGroup 6 0x24450872300a200bc012877d11a202dc6b687ff0cea1e042ae897b1312220471786c110ca086435e8c9f146607745d88c4d007e036c43e88c3190e048a015ca3d058200ac3144031910e25ea010c003147e0084519402b81660d62014c8370c61009e036892b043d009651e82c10802095438a80b306b220b2010c01500f9006613f82811155005e2a1880b116d004664380e8800f022c01340039472031c0018a3f003227dc00d8a33050229042438017086e26441528a3b002200044038771004a0d3405087130172029c1cc815d0aca00a42308589005628fc00d8a39018e006400b89911476000c51982810022201c3b88af313ee00040108025069a1c4c21b82a5073206646ab80ff0052040c3ac8dab0aba02e40ae85650b12118423384ad0966225c0508bc71b7a30dc51883431ada263c4c48a41090e2ec41f68c4d007e1be4665879f02c6138c29e8137115a03c449a88eb000e1e6408a874f00b500ae1ca8a4114661b8c15980ed00820eac2b384e3026d00a651f8011100e006c51c80c70032005c4c88a3b0aca225c1ca8a3305020004012834d0e2602e40ae8003014203fc081898f131227dc2ae875903321aa46d58d570056006451c8a330502005c0088001018e28fc00d8025069a1c4c05c815d000627dc3b88589112e0a9421b80a701422f1c6de8807004230dc51889911476377c1a18d6d131e26245798a41090e387c5d883ed189a00fc37c8ccb019a1e7c0b184b509c6327429e8137115a24d449c87ff09021e642b588f10e9e04542d786a70d7a18442e0835111121724098802880571a6c12987e503b61f42014c2f5005100960638a3f0032000c4fb801b002e00440008807004230dc5188af30e6e1dc451c89911476377c1a18d6d054a263c4c48a41090e387c5d883ed189a00fc37c8a330502332c01284b3095a15941ca88a1178e00ac0c980e304961c4c09989730dc60acc3f2881900ca355c6de80df013a327429e87e7108e22b42fe881b12461ffc6d581e90cd223c424081eb0e9e16bc30886bd0b8222240928e2f047d00ae4038a390aca0e541988af3132228ec15284371482121c1608a33050202e4053839902ba201c2b288a1072a1dc400080ff020628cc14087590eda24a41c78371017a080c166804105ae12f43c180a90196058c04f4025818e28fc00c800313ee006c00b80110002201c0108a310e3230dc57987370ee203fc0818a39132228ec6ef83431ada263c4c48a41090e0b0470f8bb107da313401f86f91466332c2b2839511422f1c01281930316063c071871302661e7c26c8973010a20646ab803b0fca36f464e853d0fce027403288ad0bfa211c1b587ff10d2219c08f87c509021d3c2d786bd103a38bc0f34025900e15941ca8331132228ec1528437147228cc14080a7100e15944508395000203fc0818a390502006c3ac876d12520e3c270835906e21cd405e82ef059a1364167844104a60234068402194720a9421b8a33050205e426780a7073215940158a39050207240ae8a410582121c2108181132228ec0d082a5072a228419889290eea18cc2c482c7098e1e7c0ce8482802328fc00d8a39018e006400b899114760a944c784371482121c1608a330502000c3b489f700861c64142862d09e208242ae804700220d344d1834b06ba12d41fe871309c60d4c05c8399051a05742f0841f095211a412189350b121dd4198898300ad00460638019147e006c00b8437054a010c00187690c5a08240238c37050a13c414880e51b561c6451c89911476377c1a18d6d1482121c1608e1f14660a042818ccb004a2f1c010803d0272014c497897b1aae17841c784e10062062c12580551b7a0042018c017132235b40218a3f00061da4142801b007a014c6ab8ccb189a2ec40638019086e0a943168209008e30dc1a3803f07da1be45198a39095a12cc0728a41147625ec1c780b30582121c1b88071038e22b43ff834304720efc2fe892f0bc213c41488719004204e40128bc70502029c1cc8359016a36f418282f909ea074c018874f0c1a118c02d40578722040201eca3f0036031c00c8017132228ec00187690086290424387190c5a13c40128437054a0824142829101ca35b45798503178e011c61b8dab050a28e46ef83431482121c1608e1f14660a0466585cb125e25ec6ab85e1071e13840598371053a166c25c803d031636f402a80cb002100f65208487058228e45198281014e0e6401e8359096a0c14018860c8023019464387e5021a049c4a585df0e8238bc0084055948212d41d5893c808f290451c8a33050205e421083990346069c1468483019612d2021ca3f003628e40638019002e264451d82a5086e29041608a33050228c41338179005a06841cc804309662a4c0158a3302f2133c5208487006e25ec25a838f00fe02aa021ca331462006c4c88a3b14720a0452082c1090e068401687e9096a00da015c8870fea15ca00bc017119e00ac3e08a30807728e4021881b007500ae51c8019146628fc00d8017000229040bc800313ee233c3b8891302ba22e4241871f0c2a24744038737030603fc08187c107be256427f87b903521924147842f0872108c16f82e1037215340f64017947e000c0158a310ed2006c06380570aba377c1a18055119a18b414284f1052203946d58c4d1762) (ReplayFast.packedGroup 6 0x1c2438033000a28ec0018a41000e002417982f1010e13640094009947628fc44e800314820e8451989910ee616140078a350ed2001c243803306c20054008801303f6005c517805906ba258400183a10582121c20887d704aa01ec0cc82ac800b28d40018a3110a21c6451d889d0ee626440a487690022004c0ed800512860024225400580060e8420880051025005e51d8773109602840b540139476000c03a8062802328ec161400f946629040038a37000607cc0c8840b1476021c03a8062801328ec3b9886d026a1bea003c007146a006c51f4007800612dc5198191000e102c5204007947e28ec18e8a3c800b28d4261843d0d16081c2a48590800728d4001870b147e006c52080050ce627dc3b48a33000e1b3c41a863b01fa26a423c8985028628bc27e800b12d601f43ae803100be18b4225876f07d225ec20083fd00021dc44ac838f072a0dd435184370aa6200c433849d069a1c4c06e858c800f000c51f800514661da4520801b14621084003800f0582121c0c080090c82190c14c80010ee200443b788a10d890046517801900be06644bd8401071e0e54014803506ba07fc07784e0801328fc00d8a41001e121c1608a31000e000c002867314660b74210870b0a6a085c3818009145e09fc016805f034206644bd8037071e0e9c47f84b50e6200a426c8437073202ac0cf80be801f28fc51e888712f5002651f888712f5001e0018a3f1466005403e4005947e000c0128a310c76002433e8a33000a1dbc00a875c800b313451b8021000628fc0128a3100121a0433e8017145e28cc02f863b035a2f1c0a08dab125e377c5d88c3705fe089470f870b11b615941ca80050dc60acc6de8011000628fc004867d0aca0e5400d8a41146e00945188021002e18ec51981ad145e017c00282b30dc6206400a875d0fee001c00084370e26004c053800e802333240a88c61023e192c2a485df0b350016010834317620fb40128c3705fe1c3c0088a3f000628c41128d570be6236c6b685fd0c76002433e892f12d615742b2856f189a0d1c5198681002e2f1c51781411b56377c64f8e1f038622b400e87ff0d7a1b7411a88890c2204941a88231026220742de8c870009005e4508401146600542604009946e008451f801b00061c2c0128a310c76216c1128a4108e21c0c13f803b0582121c01e8009145e005c11088d10c6a17ec288815d1466017c01c89a3003e28fc00d80030e1628dc0128a310c76216c381827f002e234431a815d148200ec243803d058200e44d18027101200246de802106862ec41f68c3705fe1c3c00882251aae17cc05b8d6d0bfa38bc62683471b56377c70f8549023e00bc3ff804902421af200fc55d12f61e0421282d111020e3c4c7818f00aa026c2c8801f043e1b9c5274039946e00840048a2f00060094518801711a228cc02f863502ba088401e8a3f0036290401d8487058218ec385870304fe00e4238822512f6159421282d1071e0e540c7881906ba015200bca3f00060094518863b0e161c0c00b876f032a1d7200bc009145e000c0128a310c761c2c51f870304fe00e42388a370042290400d8a330016017c2b2875d072a20643ca85530dc6005c100844b0002256438984370026265c0074009807a28fc00d8a4100060094518863b0e161c0c00483390e4628cc00584c1049a112c31a8511007e16dc02089a312f622041c7888f093a03e442f87811222200a020c8a10ac900fe0018a3f004a28c431d870b0e0628cc00584c1049a1414450803f148228fc01d8a370036000c3858025146218ec42d80411c5e1c0c13f83391466002c260844b049a18d40ae8487007a0b044d18027101201bc6b682251aae2ec461b804b0ffe2f14010834307da0bfc38780110be617f462687011bbe387c08f804d00ba1af2020c021068600f46d58a3f004a28c4001806f1ada08946ab8bb1186e1c2c519804b0ffe23c431d83390e06002c260844b0a220fb417f870f002217cc2fe87230012377c70f83fd0be2223c07386c107ee073c3088dbd0d4e38bc039403f820a237201eca3f0fea210201dc003004a28c431d870b147e1c0c01c8471004228f42a68177110e1fd4493835b1196025c278876d07fa05cc1ca889f029a14444688545013a1f945194031800618ec51f892f12d6050c3858a3d0a9a221c3fa89270dfa07d41ca889f112e053451981730bce1e540ef40259c3e290451f8003004a190431d86431466313461c829503ba377c0cc802103361d646d580310d021bd42008cc9114228bc5e38dbd02a100c600d8a370c82190c3ac8a3d090e0b0451981f70ede0934517805f00620bbc17583ab133e01dc1ae8109008900c651986430c82208c51b870b0cae1d343ac8199003607dc01d838f12f500965208421146e28fc00d800303320084012867d12f6221c1c78a3d0582121c0c08a33005200d41ae805509c2019c00a8715009e1002012ca37004228fc00d80030e16216c520847114660b740188a3d0582121c1338025005a017c0d0803712f6234c47f84b5071e04fc21b849d089e02ac1bc80bd06e6260c0eb403b947a193c1ae802a80530b042108028804b28fc00d8a41000628dc010870b0e0609fc23881d5006228f46d581991aae2ec41f68011189a00fc38785f31466002c0fb81dd0686377c70f8a2f01b6))) (q (ReplayFast.packedGroup 3 0x2902005ca33000610c438589f70ed219cc29a8299040a1dc40ae8082800300440018009000228c425b814f12f60e3c0a081df04fe03d451b84650cfe076c47d83f308120bb4519800b001a0254200800f089605b41ca8a2f058a032449b805f060e026437180230435004651e89188003000451e8918800300245188003146600440028a331462002400181df070e002c04a890b000229041d087fd069a20e2008ca3701ea03ac520400f8ede22842b2400d834a201c0b04009803628fa003c00d146500160018a35000a12dc00d8a3e800b001451a801b147d00160018a41000a03ac5194005947e000c52083a1001e) (q (ReplayFast.packedGroup 2 0x28fc0008a3d110e25ea000c0010012000c00684b7001628dc29580091466000c47d8aab02fa105c176800f032e25ec517838f050e0f24347400f8012000c51988fb155605f420b82ed035a1d344bd838f001e00244bd838f11f6000c176878d00562902007ca2f07921a3a006c003000228cc0be80090816) (ReplayFast.packedGroup 0 0xa35000e28fc0028001146628e400a807c800300040028a388003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089000800400000040002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089000800400000040002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089000800400000040002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 174, 202, 215, 228, 231, 235, 250] 0x400089000800400000040002400000000000040044020000010000000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
