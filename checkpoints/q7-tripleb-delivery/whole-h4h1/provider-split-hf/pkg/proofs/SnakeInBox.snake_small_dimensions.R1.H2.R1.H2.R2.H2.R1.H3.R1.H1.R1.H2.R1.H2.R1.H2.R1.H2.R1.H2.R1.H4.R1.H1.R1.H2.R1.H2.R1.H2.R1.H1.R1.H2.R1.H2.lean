import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c437851) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1111f7)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb4561234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043e841) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x123896)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c629c51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x11318f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2944682d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb8569236)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc56831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109147) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc157b2f4)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba35469895)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xca58d240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c457891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb255d2b8)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x72064)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdf5b724c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10815d) (leaf 0x11f88e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb5563234)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd4da2246)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114621440))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120890)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd85a9248)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb155b2b4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6a054)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e88c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12689c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1101df)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11b806)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd65a5348)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee15c1b817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x105147) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc05792f0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc70881)) (.fork (leaf 0x1131a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b23542c855)) (.fork (leaf 0x1e22c457891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb355f2bc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10615d) (leaf 0x11f80e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb4d62234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1246)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b448831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x120810)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2544681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x111197) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e80c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12681c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb6d66234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd5da4346)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xced96242)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x101147) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452895) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xcad8e240)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc78881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c457831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc658523e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd55a3246)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcdd94242)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d88a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc54831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6d05a)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115197) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb7d68236)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x124818)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107147) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x15629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x11218f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11219b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123816)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc4581300)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xdfdb836e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf46537885910b61bcc37d8a09140e2a241e7c73707971cd41e143c9909a2c6c42843c7926a24dc12143c390ba215c12d43c193aa21221d5c8c507550eb610a88990757232412d43a98246049412c43a78922119a1d2c87b10fe090a10aca75112a085444c43a188fe1bca16ec2dd05be09621cfcf191e510bd617a8d56873b0bd46aa439b85ea354a1ccc2f51aa10e5e17a8d4e85030a046354395850231a21c8c28118cd0e3e1408c64871b0a04631429b853631721c5c29b18b50e2614d8c58870f0a6c62b43858536315215ec2bd187d0e0e15e8c3c87030af461d437f857a30e21bec2bd186d0dee0058c2e86ef0b645ec435d85b22f5a1aac2d917a90d4e16c8bd286970afc5db42cd859a2e9a19cc2cd17490b3e1678b9885c30b3c5cb42b797120b8415b8b7a866f0b845bb432394c61f0a189ca630c790c46533851884d32994134430f945e0c063ea896885ff028c08a42fd8c02180c54442fb9ad21f5c6b542f59a9600046a642f1988218e462142e7836e29b201ac115006a046a172c08300f90b5649c893b04850b1e5d78bb10583155c53742bd986609b461a429b98a2314c32c429198822afc621428198be09d4630427f8b2e29ca086cc1f183a2fcc55c4105820a3022005c00b183230240a0800b05ae0b6460c810d17922f645f5800b05b20afc60c810d183630046018bf317ce2f5c1728bc682832f7455b8bde821b30245df8aab1781002e173810d05b22f6c16b8bcd05aa2ef41668bad02820a04148829b057a09fc0058f271e4a2cf2005c00b169509fe13f8b58857b0b045b1429b857a2dc2148c29b17010a061408b9082830b1c5cf410d85b20b5c15f82cd059e2fbc5f88bdd17be2f645e48bcb177e2ee45d38b99021a0adc1488b7916f62dd45b4814116cd04365c4810d17050b9e16c82d7057e30146038bf305c62fac5ec8bcb05cb2edc5d78aa517610b8e5f98bdd15662f7a170c2e116ca09745b342e185222da216ccbcf04e62f4216bc2bf05aa2eea15fc2d705b20afc15b829117162e345c28b7916f62dd45b4813f16cd0b661678b9a85af0b345d442d585aa0b3c1638b9c85ab0b345d542cf9726000c5ca42cd974209ac5d142c785020afc5c7428185360a045bf429b857a0a6c5b742bd85820af45b042c185820b1c7928f2316750b1e0058b48858309fc5ab42bf85020adc5be428185360a045b6429b857a0a6c5af42bd857a0afc7918f2116710afe0058b46857b09fc5aa42b785020a445b5428185360a045ae429b85360adc7908f1f166d0ade0058b44853709fc5a9429185022d6c148829b1e3a3c6c599429b80162d02148c27f169d0a0614082911e3e3c7459a429180162d0a140cb5104ff29945a6400b94c22cfa004c00915d6002a13ec00915d2002a13dc00915ce002a13cc00915ca002a13bc00915be002a003c009159e002a002c0051532001a13ac005152e001a139c005152a001a001c0051526001a000c0011522000a136c001151e000a135c001151a000a12ec0011516000a12dca6714c62a1212cca6514c22a0a121ca6314ce2a02120ca6114ca29fa11fc00b14be002211eca51001508e6522800a846f27b40054235922e002a117c915001508b6489800a843f1f9c00342198fca001a10bc7e3000d08563f0800684271f7c00342118fba001a107c7d9000d08363d58002840f1e8c00142038f42000a100c79f000507f63cd800a83f31e6400541f58ce2001a0f9c66f000d07c6335800683df19a400341e98cce001a0f1c665000d06d633080068367197c00341b18c46000a0d7c61f000506b630e80028357186c00141a38b0e001a0d0c585000d067e2c08006833b15fc00341978afa001a0cac57b000d05ce2bc800682e314fc001416f8a7a000a0b6c53b000505ae29c800282d314d400341678a66001a0b2c531000d058e297800682c314b4003415f8a56001a0acc529000d052e29380068293149400341478a46001a0a2c4e70005050e27280028283138c001413f89c2000a09ec00709be0012097c00709ba0012096c00709b6001208fc00709b20012089c00709ae0012088c00709aa0012085c00309a60002084c00309a2000207fc003099e000207ec003099a000207dc0030996000207cc0030992000207bc4bb001103d625c800881df12dc00440eb89660022073c4a10011036624e800881af126c00440d188860022066c4410011032e21f8008819310f400440c38756002205ac3a9001102ce1408004816309fc00240af84f60012056c277000902ae13980048153090c00040a7847e000204ac2370011024e11a8008811b05c4002408982da0012042c169000901fe0b3800480f7058c002407982c2001203bc14b000101d60a4800080e30514000406f82860002036c0b3000901ae058800480d302b4002406781560012032c0a70009018e03d800080c301e4000405f80ee000202ec06f0009013e0368004808f01ac002404580d2001201ac067000900c60328004805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x50432d80bd059e2fec5f083530b920b1c19c82e10bf60cdc5b98a9d16e905065f98bf902820b3a05ecbdd017a2f7a296ce090a5a382a33aca730ea22c443aa402594e61da40124671864a0f9c198832d03aa075c543418b831629aa337ca7d146215ea336c0c7018a0902335c7630aaa16fa334ca6d02b607140e046678456014c08a466599461b44652466387ce0c32330c3b30481197e4eb89a88bf717ec5c3435586aa304223ec47d1dd9197623e8eea8cb70d5460942c7858e2eca2e4c5c9178513b64d489ad0a4a2034276465794de1c8c37b4237939a26cc11b884e8c873b1c4ec8ec88c7b33d43938cf68c5f29bc39086330df5189e70488cb1c15188e00282588c4334c41198d2e8c3f340c67a8cf7159918766dd885f1b79186e53b835915620d8a30cc7830e9d185e53a83e70c1329d41b6830a8c0b154c47785978786165c12d41bf837e29b2301ca09140e2a22300c35f15aa0d622ffca7904aa17f623d83d886f729dc1b3836286bb10cc0bd8414869719f43428242846729cc119878714d90b8e536865509b10b6634a869704850b5e12e84ec857f1a443448242857b26e4416429b94de1bec58286f6852329bc50686310de502a603b80a904810a0632687210e290416198832d150d002e14885fd05020a6c1668c4f057a0d741a5800b057e0b5c16c8c2f183a30c45ee82e3020a2f7c60f8bb10b4104165db8bcb020a2f7460e8101177d04165ec8bc717ae2fb4600810518290d2e1a58be706f604345fe435d86f604341ae8c01182e002c61845fd8bba31e2148cc8d191617f463d829118f917f61668c4b07160e541c1c5dd18ed0b361c185fd06aa305c166835d180517f66168355182230246158c1f157630721aac2cd17fe2ff417182cf856e2f8a166c2b706962fa215bc3550bfa17fc16682cf0bf60ada2ffc2c7176917f62e48bc48bf72e0c02d8b848bcf34f40038d3e8bc735dc0028d78895f3af44e08ebe88fb11f4774855b1dcd11f653c84af1dd211f477344af895e29f22f0cf0904fa3c2a1bbcf1100123c4a1aec34b17da0ddc2e482d717910d2e1ae85e1058e0d2a2f0c5c9178d17766368a730d3231ba2ebc6370de5174632a877d0e31172e53681c9009a0f4a2e4cbbf014a2f022e3cc1d183e1844305825a8b6f36d46e48dcb037736ec6de8daf15b6369a0dbca6d036e01ec0dd459f84e609622ceca7d141a280a14ac265052a09122cbc7b71059163e47588e71511163623e89f308dd162639187210785161e37c8a6e8b0b262c4b945839d360fa474e45818afa1cdc21e457f912629d20daca6d09b206d4361457d8e761cfc1e1409b813609622bdca7d13f62c9c501447d88fa156c53c446d88da29f22bcca7d145e24b44fd40ad864202b41924577924a249c12145718d4e29aa2b6c68314e5156e50f8a6e8a2f17cc12d405b8a2e016c536455987760ee41204557912a29d22a2c47b075e11c229fc94b14f114f6306860f151114ee4be897912ee25ec12d86070a73182454445379d3625fc74e453591be239412d40cd80060794066807289b31afc53644478d361a742dc40378c26185454440278a9616ea012ca730cf61d42011c0250046011c01b8a6b004e136422344af9dce3ba42578a1114e914ce1e1825b0f5e20aa298ca730efe1d52297c7690ea114b646b88d104b514ae3988a888a5326044c28a888a4f110c4fd4525926224bc12145238786209a28ccca9197914262b087168a0f194c2734505913a29d2281c7d513c62122278c201104913ae0d0819f0b7113a61f78a8689cf28c41e384e592da2c6c4b844e39da209e476944e1875e11ba26fce09066a382a26ece9b1d3a262c4c6825a89b7096c3db889c89b31e343c7811889af2a9c08c44d39bba37c2260ce5104ee394a241c9dd136910e677984d6809f0ebc2344027804a008c013804f008e00dc26c8a6b090610e40278037004e011c012802309b21304269840307a513065358a730b221da43aa4483890613045394439804a00a421f426f887209ba26cca6d14d604641198a730ed21042250c4a11df9135e2508efa86130c2453a44d592f225dc54444d38f1629ca268ca2b14462a22264c47b08dd131653587690991095e12b84c4899f24b4518864d0e2607d44ba44cd946219344b444cb8e421c6a264c68103d1131e515878914ad13163e08a7883d329ac35381e90d4912e625c8a6a89871f2c10b896b166225ba260c7690b221e2c340875a893b127453544bf8b1a150225dc47b08d512e60f981f10d4512de1ad8a76896728e42474309860e2b4418444b194da10cc1e944af9dce121477444a391a62a22250cef704f63be224fc65512d112760d981b50d45126e4df8681135912661e389fa892728c4247c6550e21110e44384428913216c4e28826890726fc1e989df08ad11fe49689b2884b109453b4457935a1a045394453925a0c3a223ca730ed219dc3ab4445895a29da221c885048507060e08a6c888306840f7825a887f0d6453b443d90b2216c544442f8fa225a21efc3dd15a20f7a212c8f506c1104653986810ead0eb61d68a7488170f1c187440784f6128a144ca6b0ed21a0414443fb8f622092144ca6b09fa26fc352428385120a0c12043f984da18b433e8624879f0f3c3ce43e786660cbc12c43d593c627941e9c1bb14d9) (ReplayFast.packedGroup 6 0x93c12247bb8ef61d7435547ad838a07241f34225844a1aaa3d5c24d0482053c1db81eb0f5305740a6418983122b0c0c547a7838a072412c47a58d02156e4df89aa890b156c2428a788f4729ac01f81c9031d1e862cc84bc8f3f0a7414f82408f3b24a449582428e5310f439483c28f371f3c35c4799841a081c4b447979c2e386426f8dfd1bbe37a22c2ce9f0b091e5673a8e8a8733399471c83988f27383c71147919bca37fa3c7cde51bf11e2e6e08dd48e3b0bec6d546f59b2e36aa2f3cd971b61178e2f385e28de733ec68746ef99f63452373c5dd19c91b766678ce48db7333c67545738ae632f21bec37d19351b666408c9a8dab0df464a46d39902325231fc6210dea3842310c3970de637ea1cbc3970dde379a1cbc3870dce375a1c3c3390dba370a19cc2fb0c4236b217dc2fb06720e1c1cb8d6085f70bec6cc43398c760ce436d8d268c7717ec36c8d108bf7178436a8cfc8bc317743698ce68bbb177431d8cd08bbb15cc2fd8cbe8ae70e342ee8caa871b0df41c68c9686fb0e141be8c82897f221c2a4826b0ace12fa283c0ff01f6141a290c9e90a411476521857289c7293448644af949a14721d1ca4b0c7d09c61d18270856f0adc38e42e1856e303417085e118490e1615b838509c6303a23ec4af08f91c3e257870e8df71bec38747879d323ab23c2ce971d591de674c8eaa8ee33a5c755476d9cda3a0a3acce6d1d011d5e717839c8eab381c70e47539c0a38723a8ce071c351d3e7028e1a8e8f37746f947459b6e37323a1cdb91b991cfe6dc8dce8e770e446d142f59a360bd239ccd1d05e91cde6798d068e6b33c4683473399e63422398ccc719b9002e0058cb68e5f002c65a471d981a0e1215bc71d056e2f9238ecbe117f50dde7808376872b3bfc1bb438b9e023c121c1ceff1e0902f605e8c9e866f02f464e400b817a002c65042cd866e321205ec71d07060e541c580bd059a313238ec33719111c4e19b8c8686ef3c0c1bb44a19dea128223ecee508f91c3e771847c8cbb3b8432e470d9dbe1972257cebb095d1bee75c84ae8b933adc2e446f99d6a17222c2ceb30b091bde7588584873b39041ce439b9c7e0e6a260ce3d0982390c72544c18982396237acdf70de7378c377cdd30dcf36fc36ecda90c430bec6ca43919ace0e421c7cd65071d0e266b183888bc7357c1c342fb872e18842f18d5d05f635b22f1c5e31af518866c38d8885eb34b417a437f9a560dfa1a9cd2906a5179e6928338872f1b6c1cb85e71a46188469945e78bce350236dcd0d0db333e436acce30da7333431dccbb0bf7329c2eecc93071b0df463f438598460b821bec5e10bba0e341c28c4518420df22eec5dd18e1178660584e397c22fda163cb75058d0e7e5b982c686ef0e7c1bb85e11e1d0dde1bb8f16873f0e7c27185e11e19138e1bb8f14895f138c76784af1d89138e2718ed88b93172476684af1d8517262718ed68b0b161476584af1d8116162718ed4873b0e747218e4e873b130472e439b8736390c726439b8982396a1ccc3991c8639221ccc4c11cad0e461c8839905f635d21ccc5e31b050e466c38d90871f0e3c1c882fb1ae50e462f18d80871f361c6c7438987120e3c17d8d70871f178c6bf43899b0e36321c3c38707120bec6b743898bc635f21c3cd871b150bd617a83870c4234ea1c3c5e71a910dfe1ce837f0c4234e21bfc5e71a8d0d4e1cd83530c4234da1a9c5e71a890ce61cc83390c4234d219cc5e71a850cde19b8391017a31241c443378bba31d2170c2e1071e0e1c1bf8c4685c3177463942c786a61724163833905c20cdc2fd43cf8c7629ba107c3c304b620ac107884e800f001c1e745478f9616122a0c26b0a8e1502300ca770c011b4638186ff12d11b3e4df89ac852b000414a407d84d602dc04e807c89c329f423d84e0897712ec53e453d84d6028403e453b92ee25e429e853a85cb09ac17246cd94ee02ec1b040098012295a013c593004d1b2e13584be898f00242634457895a115a364c5bd15ee170a363ca6f0df62be437c446b88d629f226bc4d702390f7e1ef8a7888cf119c53e446f88de29f2362c6f714dd1b0e37a8a6e8d831bec53746bf800e1e7235ec6c714d91ab63568a6a86070c0c53a46b980021eb2359c27b149112d600287e884fb09f425a436386c629da358c36114ed1abe1af8a768d571d5453946a98ea229ca2c5c2730b151a9e44d8a748d4b225c53a4245800209122b7c0a514ce15ba339c89914e909de13b891887b30f6453c414d84da0532182c30514e90c1e1838a7486170c2c53a444984ea19ca12ec26b00f900ce12e8032837b06f453643e187c229e21ebc3d714f10f761ee8a7887b70f6c53c417584ea05d213cc279089106e60dc8a6c8327064c535418d831a29aa039c00300e506260c48a6a831f063c5354191832229aa312c26d0c4908ee003823a8d47253c53c469f92a229e234ec6ab14d51a6e3528a6a8d33254c53c469184fa293a344c9ff14f91a165018a7c8d0727ec53e467d8eae29ca33cc6f314dd19de4a48a788cb7280453e450193fa29f2234c46914f912f6135854087031d6453943558e9e29ca167c009097906ce5358a7902aa06cc0d583128087010c2808a6a817b0e0405e8c27021a307460f8c290bf230246068bf9059e05065ee827f17bd02f632d83551812))) (q (ReplayFast.packedGroup 6 0x23cc544494b84ae1ae2321c6431295229e2c88380873f190c4e7839f1b96376c6e288a6859b0bc46488a6d14d631f448882cd193232b244cc64311311d5e4e7875687330e7c4e783988b0b190c2c246f78c861bda260c9cf09811c4e17887128bc7236c2f142fb85e2236c16382fb1b610e2646d83888bf70bc416385fb1a290e3e46d838e8e77236c39d433785e20cda522c2f105990df616382f106f902f617880bc872f0b1c46d82f1072e37e219cc2f111b60b1c19c471d858e0bc446d871c8dcf0bc416386e68bc30bc416385e08c430b1c46d82f10c410e1e16382f111b60e1c6ea46d5858e0bc436a463b85e20b1c31d457385e20b1c2b9438d85e20b1c1c6438585e20b1c1c2410d85e20b1c08645dd85e20b1c2ee8cea8e63002c39846fb8c861bea23ec64308f91c3e321870e8b93190c2e446f98c861be23b6c39f0ed91d661cf87588737273c1cd439d939e38c41ce4a43873e39a2520c39f1cd528fe2c9859504851efe479869084af1efc12b8a74947b164c2ca82d494431d8c510474194ea09541b683028c331864539473d8e821cf412d4a3588263aba516ca6f0e460a6a512c25b0fde1f2c4b740558236046404f8055048128863c1868d0eb5287e3e888f68d4b1a9458a867294172204441824292a3282c4a84a118176046a501c1b9158a0702500ca7507ce0c224ffc9a50d5127f6145828f048127ee53e8a330d0527ce53b837106bd27c651886550e3127be53a8371061127b660f85f9183927ae53a8de109be24a234fc91d0fde1a7a4f4c76f0d35279616382f1071a14642b9866519210d8653b837106c1277e3218e9512921e1c38786f913b7128438684391389276605f879e93a727544b487d110d10ade3bf82b690d30b644d4435b94ee0a341ba835a8e5f26e44d9400b85e21cbc4e98c8f11ba21a400549d3866e002a46ec91118f50e7e72f89331cc10bc6620839f1882310c46e82f114dd23760aa8a6a873f29e41e78c42858f0b1c27f839e91b7236c46e8a74939f38d471988f4938b3c1c1bb4869859a02f2025c86914e9008e025802300651f760e287dc912b217444a49bb92261cb412c41b5909e06d41e149a7946224b450249a38f5e1f1c35c4211842225c245ac8b514d90fe612185250ca60fe24cfca33147a11ba01cc0390065267645b8a7693332bd42de49918bea17dc544450595ee14124c7c2c10aaa0c224c2c21904261a923fbc97f15ea1fda024c023009200ca3fcca7914de044c09686350ff207d42c3494d925a28c44ea864d129a25c2365c5650d951fde53787210fed25fe53787210c6a161a4b3c827042620920f7c67903de1b124b2c7d104850846108896892c729dc14b861a92b70b9c038879e914f37646f78e01114d254e1e1825b0f7220b24a8c91d0d11253e51888d091a7234c4164417882e2a1a4a6c1f50e3123e651688f892973a543c3889912933aa47428e8e83b3328c0ec8ca49283199464886d29257120420349299bd237f4709450994de1b0c58186c485c30f0c2c48508856f1594388410d856e0434170491980be0c0a48bc2730785245665186e11949244e53a808706660c22488cca3039a3292486ce09068a382a35eca6b04b21e9c01e819283e729b4325897103e61af246bc8d714d9241e1c18394829729b41718655029524166658cd28a6b382429a8e0a91f3276c00448f78f621ae2473c29905260902471c84d1632213a470c50d109923766ac82571ab5236e6ac87bf1ab5235e32a89d705c6052e0a586bc914f1d543cb87571c561d641cd88a6917f1c7c45f48d395de20aa468c7211039232e3de82bc918f189412148c583e2161a461c1d704f122fe3928a889177385c715405780ae1f7a133c267048922e60658a868f930f0c12d87c910a522de1b884b6916b275c17148a78ee239ac44c88a59cfa22767498ea691371f544ea885291331bec37c84a10e1a0e0c21c8394912f1c8c12d48958a1e27744274893904e2c5441448898a9a12f2281c5150a0521de1e1825b0f720af2439c7230ac61c5a423c4f9104e211c0b38af50b8121c62a484bc8ae314fc0f8869882d313ec41381690ae121be32487210e3121ae0fa81e30e31136e4dc81638f7a20940b1882c875b29d41d683ab0aa6136a434c3ab04b61edc353483794f226e448d883690cf107c1ae455794ea1ef450e8556909723b427e884a8be717cc220484b8aaa1dbc2dd44859442121453a484782ce058c2de48418cf2067c2c3483d90d621a4544483794f21fbc3fc40c1817e0304120482383da07ac3cf481d8c9a1c6240dc9cd103326dc4d9423984722a223f2c47b0fc9064e535818d157a064a396ca7504a60cbc185472987861cb4394481589ea0b5a401c68b0d0e090a0bfc17f0481200605d83648fff19fc33d82428ffb1a344ee89a88997193426547fb84b60f0c3e588528ff329e434c869f0f7218d412d47f78c6a1b0a3fac91f1242090a3f9c7b30d711fc62b08723092f1c6c584871683ab124424b8682839f073c0ea83e68fdf25ec4be825a8fd705ec535856d0a5d1fa611986aa8fcf29d453c825507b20f8404486168fcb121428047e38d0226ec4da4661876219823f0ca750f5a1e9c04383088497092c12247df807203040bc80328fbb054c0c847db94fa1f6624884670f8707b40f582408f83) (q (ReplayFast.packedGroup 6 0x29d44768b7e970329d41b188ef16ff15542bf4b7d93820f825bdc47b075e013c565846e96f329dc5bbc37116eb02ec3574b7381420c825b8ca7913721a62236cae108d92c86175832893db29dc2568b20870b0e1408689ed1811189634a8624963b25bc58e8970960f0da45834a49867e237c5244b6f94e61d8c33a4b6d86a633fc6894b6b898239e239bc6570e6d2da60a783d880d70c0c035830a86a729041a945e39482178a1bfca4106fd1ce6520873885eb290417a433994820ce238eca410e390e1e52083869493292412c426184c209125b3c92d16cb27544d94b639d0a0e4474986430f0e39e444c8e710a6e3a9a23cc0c700a600ca23ac47508f22ce25b0c32900ce0c825afc4fd14d51a2653e8a0f10fa1a224e2cde91c061d5405c87710df612844e284390e1a1be47538e9315622c0c70b87970c4e37d2482cd030c3e18f44824b5d94de16243634b5b80b2046227dc3c30b2e13ec449493d938224f449983d88dc7328c3718ca490db36ec4368dbc96b3340466486dc965725a4595896a96af290474286db19fe344c1a98d9b1b5e37146ec8de91bfa384c26083911d261e1c36e86f30bc61bd43c5878f0f2639ec7478ea90df211f425089070872197437b8b559d463a9429b8e710f292bbe74d8e9d131a2d1234ec6ad15de1a725a9c3d902ab05545374b51823e04bc025408981120f825a7c7750cf115062af8540969b194c3124b4b890a11ec3424b4981460c82307c60f09f216e2306c6070c1a13725a3ca270e4a1c52520cd210eea347a05eca41017a2b2464c40bd817a32c2564cca3194a32445648c8e968b3a6c47c8e9c902b165440a4b4394de283c2aa815516831d8c33c499d895a267233bca790c6e1ef433b8b2b0a7d2cfe3be8a72967b094c1eb444d890a11343424b3b8d1a2b3a55bc36506f20dac54342e5956e0b9245ec0a50fae22f419045998b32166c1214b398396071c5434b378a9612f259aca890e4a28543624b0f93662c3c4d44b3398fa1b645358cad195e244464786d2964729dc473843e964329dc1428acc8e6f07bc12d44d9947625a215fca6d057e136228aca6d0a2a1cda466ce131c2a189c6fa878e894723342514b1f8caa275c4b44b0786e62a1a566c36d06c51cde536878d05c5075e75185c883a307440eb83e68e671dfc1aa423d8e6e1ccc67a8cf719da2b3466f419d8b7a06742dd4239847a08e243cc26506411db613f86a88eb336ec43c8dbc873b0e743b64389873a1d621a9c35307110cde19b8cb0948302f4659476d94821db21c8ca411cfd0e3e1c788db07223692560c38f1b412a7e1c78d9e873738b41cd477594de1dd2541c0ff15811a7e34f8a789443164451048a791da2c1a3c1ca730f06229a3eec7dd14d5280e53b82850d611fde3fb8a6e8f771eec53947a18a9a1e82264c92d14fa246c49984c914f126160858a9e8073014c01c48f987e62a0a14ac3b1049e0a52352c6a514e914165018a6c8433240447c4213842629d410c850513092986316867b0c490c8e12b832281170b04530808a8db31c4c36c4b1b812e046a4b3c9bf12cd2c663de89b910492c56519865a962709141204b1194fa15642344b078aaa2c1a586c4f910552c2e2ac8244960f1ef450e889e92a329f443e8a2f12a12c0e715839a95fb24cc496846895ef26fc27e882495d321f45744af58c621892579c21104b52bae50d869095d30b545078aa295cf0ed41db824089df13bc16b4a9f81fe03ec1fc475782362a7c08e40b98eae1d6201cc0b902f200e2572c38d0ae614644888c8e8fc7246c4ea87e29487384c260ca431c4e1302571cc1f0262307245dc8bb07352b6e6dd8adb1b791e4e3c9839895bf016408e4add94e61aac33a82330efe29b402c811695af29cc3bb875f0d552b5634a893113512b4e4e089b295a31f541e04acf94e60d5457f867c890b12145374ac58ad221c2180c9d506012b061d28888957f337c31e8ce919fd27a653584fd13d1229637c8a4111491dbe75386f88c5f29bc3b7862e882f106c20b461f9a0a187c66f8ce895771fbc4b84a6584ca1f02279c4f305ad13a674d8e9d0b0613a231cccf50e7a33da0f2c3c714c907860f081e5150d05560aa863914d52ae604f825c956f02dc05c824095070fc412c898b15052ad670b8ab39d4e38ac749839b1563290473e4aaf84c60ca2555c43305cd2aa63b289c70d212a9e53a825315312a9608a8aaf022d2a8e5198a04953b1f5c1944a9994ea0c2c55183048fff29cc3ff852e952303f407c8a9114e52a5e3bf8710952b028c1924a938ec615542dd4a918ec21ffc3544a8f941e2812546ca3114092a2e001833f04b12a1650786789507000c12d4a818fa61ae253fc04d140529c653681bd153e06fa534c9bf1369299e4f1830e94cb28bc5024a55923a2952531c05d008e063a52fc6750d5608cc0e0415194de05440a78679141a29e252eca6b02aa063a3b3c7610ece063252dc0a3022d0f3e08c8065022905560aa83cf14f129662f88a57806a02b412c4a55945e110c5024a538c3a3712528ca310d0517c609180990235079e47a836283bf328c65281df03ce096228bc5f10a2d293e0c58085031929360938129150d02ce059825894970284172404f94fa11ec027449994fa28c424c4a4984ea096a523ca7706c22b644f949cf91d2) (ReplayFast.packedGroup 6 0x1c842244c6d8cda2ae2635c51919a9316637a8c591cf109a605683210fae09a2634c7a70381319e49e89ac98cb1cbc4d989c107b1318e1ce8c6189820e6243ac5190db9026e1f3809a8eb336ec6de875910ea2a2262fce1318bb3824705890d14912ee65dc8a7c98b719344c684e498b31e2c52084c0949323945244c578dba2e4a62ac4d1140922ee3de8b7085e3380445d82f083e7052c0f94c538fde25ba285cca3194a077c139850a98a337d467689051a2e0dfc54f8ce919fe1d0c6d98d131b920d4c5f18d9b0e8e313e6d7839e977f33545df4c43811a310a626ca7318971df459d4c49800a171a5dfccdf157e33a45df4c479bea37bc620409b86520c94131809a988b344c1a94c4386522d840594c419c021d543cb80b916061dc45588e93187f3a9c61ec6f90e1d30ee70084c10eaa1e5c581839d073130e609d8a86986f028c333426584ca091261ac48701ce0ca2583c91b0e5d18ee31d85e295e7039c58341f383e62bca619c0c5013e045244ec89d113130c61db8ae713fa00ea617c3f107e60962616ca3b18571f5c19045978786165a614c4f9104d2ade48d89d50e5d29066f58dfd119a290470945f194f220041bc836b017629ac01c80d7156e2ce45268229044206443ab85f10fba1af40a7809f04c20902527c0a3045612443ab8a5901c203745274c278442063213dc27b16712bd63298af4984b02643ab4c21925a3082611c92f143d2d5e36286c30eea2d5a610c68114d103660a780d9117229343d4c2290231191e6108a788c5318a432386248afb07ac3d443cb8afa0f2a610ca1d106d306e50789a69833028c5524c17943628545444c1581c203740c646198b3218622b3c5670f41304e53c87bd1372287429f4c11925a28bc5474bf997f229e2607c1530751303637a878a98171ec45404ab781ae2ada603ca7d141e14025bdcb7b14f92ff65378a1d0bad1f363e68bfc980b29cc34086a8980728c45b1483d9b7620f46de4c0186ea20025ffc3e107ba12145e04bfd931625aa2bfc7bd0afd2a2e5848a8a97f7057c2df4bf989b620da58fc7d5163d2fde2b48b368f6b17b4424479b8f6a1e6a483c5c90e1d155e2aa855689ab242447f84d48b0b27142e4858508fa19744834bf5921a096419fce09067e382a5f8c9b913692a2e08f812f17dd1b7e13987a683af3a9c74781d70e1d1b5e7048e0b121a2a2c29a46cb822604b45f7454b8a961b2a34fca79022604b431a869e8a171b5c36f825a89df142c16c84ef04852fbe3f7897309ca1f2c326825a97db28e41804597912613e42cb4bdd97ba096a5f5c71d0f152f6e27c8bb1829216e25b1cbdb04852d5e0aa819091b3236445f435986b229ca5aac7230b2d2bc64278af110a52b96432825a858f1e4c1638a4189be377a431c7230e4222fc431825a920f128421c8906938b3a147478b548e1b1c3421c48db88e611dc543463f976227121cccbb116c50bc65d88dd116ad050665c814115c90b1e6e88141197229041cc88db058e0bc431f8e228c872ec432149df9762277a1cfcdd117620e7a4f2ccb90282279244ccbb111311e2e6e8878a85f732e40a08a4105f517ee0a08cb90bf51d1e6e8874689a73744269437d82820df21cbcdd1028232e452083968673050465c83388e3b050465c871c8dcf050465c86e68bc3050465c85e08c43374465c81411482188236ac1410da918ee0a08cb90c7515ce0a08cb90ae50e360a0838c821b05040864519997214622eeccb902821772005ccb90016331466e44a19762128221ccbb108712fa66e88dd897cf32e46614be5997233025f1cdd11bb5120e34689b91246120a5f0c2d913692f7e47684ff0b75155e476855697bb1f2c3fd8af1109d174e2e785d310912f6e2928bd98ca625a21fbc9030a2221221acc40107ee10142018a7714de1d8c2aa8bd517b209fc1ac4bd991da1c8c39084030aaa1d8c20289d5087e186c2dd89ff09f2096c5e18bd78e061bfc1084bd585362d4a5e9ca7d08e6121c2374bd19472246c2c0c7d512e50f2e2c083cb08792f3e53e846f159611a25e6c5bb17552f2e2428678963b192c4be8b1c912f1c8444b4bc9812e045a5e3c14f02992c7e51c8b1e978b05244274bc384fe1aaa5a9c6c50d8e12145a9403b807611e25e0c1550cf1276e336843e91730f7445c80d987b203641ee40d794f229f4239846f01ae0f821c3ccb91ba2050419c878b17660e1a387cbb10e1e276a5dfcd0119961b725dec6ef06a52eee5358041176d2ee6496866e976f29ac0a78bb58852062a5d9cadb1b4d2ec67778a3b1de11cc665c8cc30e61187e677861e975f153c5d4cba91759074653e892d0d09073e0e781d102092eb62df8aed0b852eae13f843e918b07d446246eb82ce20aa220c6eb0cd616ec0af84408d271a4c0be8a6c975319e422086c48f53053c3d44ba794ea1edc5bf4ba594fa12442364ba394fa12b4027446d94fa11b42334ba1826e045a02ec05d04b12e7e7478b9d9c262daa5cdca7717330dd43664b9795623a4a25dca7d092212ea5cac3e706090606346865e82ff06040bf4b938de6178a5c8ca7904aa11ec1f04b8f8f1e1e4a5c6c7cb109d2ab61938aad0651087667a821d19ed2e2e53b86b115b21aba5c4c7a7170f054c0c74b85876619b21c2c38502812d6666a8ce916b12e0e54f8db296ff)))) (q (q (ReplayFast.packedGroup 6 0x9ac04f88f70eae1f5c63a848704fa29321bcc2cb0be10b8e6d3861d1b661d0c6e48be30e8e342c37985e31b3a36bc6e28be905c61e2c37a86011b250b8e6f78df51c021d545838e710f2e0e245378c1b1dba29e47578deb1bfa387c521427d86f2088c13e41d5876e0752138ca6f13aa29cc56a877f0aca213449782158b320b641aa41d595ce239c3ef416d94de03640d18a7713aa29cc536868d03021df432a80bb12660b8c46b85130a4a075451d858d099208540b6835483ab153453686550efa1c442e8816d112e1d6c37486af13e6075210ac54d0e361abc44b81d591de085206cca73034629dc5378a6b01de0364499892d123624bc4988a7d14f212940ea849104e210dc06c8a6f14e610ec5398a6f01b224bc16c8564887724bc4988732886f02ec051822b0eae0c940568a59024e04a43d081530a9509c624884a501de2754536868d0c321d9405d80a3169210dc19280ad0fae10ec4d68271138209a405387a109ae046c02d8233109e06d440288090aa623941b086a68f4329e40938129194e0ea23b2c49114f202ec0518b49152a02b416884d7024e04a41d481531172152e0648a4d11b6039c1ed41d581b224c44978a7314de1ccc30e8a6b13aa29bc66481a314e629dc06c892d14fa075463e8a45017a1cc45f38cd7047a342c17a8cdf19da18f46818d1706fe0e3c252891b1ce229e476e892f01de3a14757868d0d260b6416685650a962f9464080bb0dba2efc3798d130bc60d4c6ce8ac10b6e1d0c5f187470eca31f452280bd0e622f9c6648cd7047a29dc06c892d14fa342c17a8cdf19da29bc31e8d031a2e0dfc1c7861d14e61a341668be5125e0b642a58c81177e344c1a98ac10e861b7437985e31b3a16dc5f187470346159405d8a6b0d2627540ea84a5123639c453c8edd01de3a1475782cb17361b3470f8d9306d6179c5298be9188e3a6c74e84e907e20fcc1108c828ecb369c6d78a5317d2387c6f78df51c021d543cb838914d6311c5818bf9156210a44ef8d9318b11cce3b184b5947e1aa215fc5990e650756498892f14da1a343be865506aa235c33e82bf02da1d94388871b146e257c4ab88970f6e16244d684b5136e236206cca7714de29cc603818114da12944ea89a901de068c53580d903aa2a344ea87a0951b02ec0518b490456046c33387d714b2049c09488f704d62adc5698a7902a62b9c45c40d998fa291405e873117ce332466b823d14ee29bc5398c071a160bd40c082cd17ca334c30f8d1706fe0e3c53689d5135229ac34984a501de068c7428eaf19be2afc31e8a8d1a263b741a98ac1160e26cc53c8e711382213460480bb021a320436e86f30bc636742db8db517c61cfc3a38bf91c3e311c5f48a53184636bc16c8da704d603625fcca6f14d63a6c74e8583131a0fbc1f883f3149a320c3ab8775153602645a287a70e46297436340d9817629e425280ef085a2a841658c7f0d622b9c1b5826501b20902426c9d514e629bc3d0c9a9109a15962b287a08e1329e450e8bf88e031edc42b882a834729bc476855514e61d8c0d18933125a246c497893114f239c451f85bb09ea149425e86ab0e1229bc476866b0ec61aac2aa85bb09f2065426e8edd18fa291405e873117ce332466b823d17e60e145998be519a6187c39c8d0b1a2e0dfc1c78a6b19be2afc31e87010efa344c5ea8c8106a610a436e8ac11b261bcc6cd85e30b6e36d42f38be30e7e1d1c5298be91d0a3abc70f8c46834729cc0d1859313aa26a4426ca1f05b1068e5378a7311da19ac3b185550b7613e453b818114da27545378c070ec615546458ad704661dfc3c0884d14de068c60387630aaa031c0628ae7136627046558bd4909b2c1c4d989c1137a26dc3098b350eae0464117809f1099331e60e8c39827230e247bc2d911ed2f5e44b8bd6998b14944d44a8d941e2a3215fc24302860afa661c7f111a2096a5a9c61d18a1184e53785550c26185459acb3514dd213653c8a6f00b62a84029884d15ce16245a948a793222eb20d1ca790c8e068c4534ca99952178a660ce9b1d3a13741f983f10b3d32fe01b85b8997b26cc40d89bd117d15f60bb857c997726a43fe86930afa29b265cc22b022932de53e8ba50fb607b40544a25827a047c0978a2492530e645f48929098132d61f883e099673a4c4ef87871cf239c429b8c3e995b2c0c55889de984f071c6134cab995632b2658c27f0c0132b635486ab0d2e0b6438186ff0a4a10ba188c05b062132ae2c98b370e021aaa654c8750de52e7631f8de90f2e3a6c74e8dfd16060fcc4c68ab10dae2e744ef43dd87ba2b841eb4ae59b7636f44368ae497f72fec2dd4a439d0a311c5818e9b1d3a0e641f9898d1485329e0a988b89943263447c4c8198fa29ac5368c911222320264fca5317d132766d78c86993715dc4d94c979c12382c1a1c33b06862a1a627cda70c3a313a5daca6b00822ed264aca7713b5324e68b837e991b2f8c6f7863e99171d8c3554c89995a2f92596c9ad165a26a2521c6d71485321e6e28be8990b08ac17f4c838d7a0ea46124c818da614622a5c10d0a96302263fc7df14ed31e602180411049310e1ec83d708aa310a63bc199031907867048e0b17ea0d0c19d81e098eb027c190459791da165a639cd1306a6366a638cc2f1d3931be5818e1318c11126326897d0c6a) (q (ReplayFast.packedGroup 6 0x140e4818502886f010421b4cdb8ec60a6a668c5131029333e3eb87d5169131b614e8c6d0f3d33361e187fb0a1a0f2265dce130735270e4e189770d3132de5608db280fb07b403e450f8a1e213a437c5550ec607ba324c6490e4221ba657cab90ab1231e40188c695f72bec38d43658cda0d92655cc1f006e30722a8c5511192227a653ca3b09b21f5c38880a5064d2a562488a9498772eec5208c3a9843225c3634b418aaa2d0237ec6db087102de05b8c208b03225c37e4395945e16021c1c38307292a2e52e8678944b2a2c5124c9b94e61df41c04b7389222dca437c71b15f621ba63fcd9b18e32afc6224c6f91da13d45494783821a30243b1878298c70434369486d9b661bd66e48b9a8c8b027412e44b7817612da315c9270c5619143124639990e17c443686f50c722e4a62bca6f199218f462b4c5988060a3a623cd93179131065dd8e009843027c08e47a18f4229e25fbca390faa2caa5f4cbbb18812c4e7018e16807300e45894be791c6051c4494be581461d5a359c589087a285451486b28ccf19b43334be3807a01ca5e4c5e7193d2e7e51e8b6e95f32be435347398b262fda172cb9f1d450056009801505c918a64988628871f1ce41c742f585ea0e3a39dc7390e75128617a873a871712841c5438389420e0a3a3cbe30e8d2eee5f18dee97372f8c6f64337866e2f9a05ec0bd17cd0dfe68c837e8dcb32bc5f244418dca110215fc2bf14e52d5e2848b5695d71a5c5754b75991629ca5a8c9d518411e6e43d879a969f04f45a8499d933a29da541c0f9150524fe49f8a7695eb1594539457d876e15f213ec4a504f924864908af48aaf155c53a4b3384fe1fa2375c15f0dd500ae015802d087d0c4e0aa8312948329044f54b2d807a294e09281c9009a01ca147c28f14e6294c2ca4abd8ea202e455e4a5394e62754053828f14a6164a546ca770c360a645464a538a4a294c4d4478d8a4a1e32147c28f14dd2bae53685130efa22d2065c0c901960f7255ecde91c06385c3c88c6e94872b9c3ef43dd87ba29e2147c0a713aa29cc56a8ab718461f5452180f9154a21a44e08933051d1ea652687a9150d2a9616c89ac8f43049c0948a4d0f42236c1f580d890031a344004a97949a284246bc65311ad0ae615c861a85a301041ba82d0951b0a4c65b4a538d2a1a5c3c648d78ad62a5a3e6c53b0fde15445d6425f84be0912277c8e300b60452147ca6f0aaa28fc3b187d514722b1446b8bd517fe0b64277875b112e1bfc3e6403b851e00ea527c65317d929260f581ed13f9290e51c8b63146f15a444448d79472235a4a2c17902ee090249fc285173500ee0bc803a92530fb41f5825891ef08cc56748ef98e23a6a472c9831d3923660988bc891af2fdc5b148b99a16311244ec77d0eb522562b48524909b2dd453b48018efa0d52306ccff177914e674d8e9d13123a7426e860d130614e22fdcbcf076a19b21a9c5fb06a51f7e23d8bce8f7f194c38a43f78faa0fda3dbc77111391e3660582428ecb23b44de87648ee7146436d47658ee62baa398c12b02311bde5818c628de72ac473c8e931d1e3a9c75181a38df2068a377c91b14f1123e51c856b0f1a123a352c5d1165919760c88a9b031d010e0218766859b0b345f2461996662f922f8cdc717d1178e165861a8ba326e434b8c9a8acb16443bf8c8a8a9708cc33e41a98352069408c44d787521d5a23bc945127e26ca21dc77d159d10e631e8cfe886f0dd415a42ef8d620bbc194436b94da32444888386868b29dc1b686b0867726f43b987be85a30b7415a4271977627f2113cc1f026e30720dace191605068e23e86f7094219741c5843906ed036606c8a7882db063407bca5d169d03661f08abd07b5029e537843b14ee05b4248827116921f5c0d180bb14d603644ea8a73160e29e413e8a6f014e12445a480a301760b445528c8501ee29b421b8764814f308c0538933125a13245e98bcf090a11dc0518325015a2754472833b068a0dac11980f70456089c5368a870d1a225406481b514921e8402d803d019911de35285530a9a0dac16c8525046608ac1aa81430369029e2488b49014602ec5838a7914d626a40c08ad310d21a4c536826b149e199c4008ae7014e32ec120443b94fa24b4603436b8146306402d836a886f24cc0c043798ef61aaa0eac74509a6337c676863d1a0639c453c8e851bea334c55f8d1906fe2a7c6d98dc917c637b47008755017231446898e9b1d3a0d4c4c683f31b361b5c6d78e171b8a2c0c494416d98fa291405e873117ce332466b823d19be33b4537863d1a061ce45358a77034603644ea8b0714f209f47388df51d5e306c0b6827103aa3b746048933017604345e98b3317ca334c55f8d1906fe0e3c21b8da70c3a1d146858d1306a62b046d98dc917c61d1c70f8b790c02377c6c98ded1b3638046d787551b8a02e45f48de90f2e0de221bc0bb086a10b45508a4d023208a41718a8686f337f4521436b864229643eb82750786213a171c36b0d5d09f6213847704f9075663e8a45017a1cc45f38cc919ae08f466f8ced14de18f4681873904e230240868b3317ca334c55f8d1906fe0e3c0d18a77017605b44ea8a7301b2060464086dd0dde0d4c56082e313aa03640d18a7714e626cc4e089a914d61a4c5378c1b160e29e421a842d15420de405d8ae103aa) (ReplayFast.packedGroup 6 0x33f46398edd14d6052c4888e85123629e4214833d13aa26cc48d8cc914de29dc30e89d518e63b74757884d12be0dc46ef81d4867b369c30e8d9318fa291405e800b17e60e1436c8c8919b208f466f8ced120a1cec3a288ed136624c41068a3f1c3e246c7578a6f199218f407388470cd6334c2928abf02de0dfc4af8a9f181236cc6e483410efa125c2658b54857336cc15c423b822618d42c0415f9236289206bc359156e29cc0a5823b14de2a8467e8a7914ee035c1db83b5067a18ec5ba40d793aa29cc06b823b14de15543b188ed17fe337419e866b1526057c44b898b16ea1bfc38187cb12d518ee119877f186633e219ec2cb175508ee5378cfd13aa29cc06b8e85029608ec70f8359051e0cf431d895f181118ee30e8da71b2629ac4888c7d17e60e1436c8c8919be291405e8cd919da24146648cd3157e0dfc54f8db31b921d8c31e800b047a1cec3a288ed13aa31cc76e8eaf0c7618746d38cdf18fa291405e8cd919da2414005823d1b261cec3a28cc919a62afc1bf8a9f1b6637243a380e717e60e1475781710a4a26a46c9868d1902342c622838b1b361bda31dc66b1526057c1a0858b8d1a326a1a0cdf50e8e364c7388bf3070a31f46488c810dba2ef46cd82b90c86137431d860b18390cf607389d5191d0ae66fa88b4847729bc4ea8a7319fa0d641478c731dba369c30e80d711da08ec535814b122231f406b8bf3070a1b646448cdf148a02f466c8ced120a002c11e8cc919a62afc1bf838f0e8a29cc31e8a770076387c7388a79051e0d647578cfd0d1a1a5434b8c81074a1b746fa8bbd19621804560866b1526342c0628db302be0e2c5738dc91b3a33743a38daf1d0a1c8c26e839e847729ac0a5891118fa2fcc1c286d91912337c52280bd19b233b4482800b047a33246698abf06fe0e3c3a2876314ee00ec70f8e7114f23abc65886010cd62a4c6858c9b018a057c6228c8115ce2b041c58cdd1b66367474287210e4637246d784dd0e8e0e7c6fa88ad0f91039e2ca8c6e81c304dc12c40dd8b222dd206bc9d506b22c1c67e828f14ee02ec171835914f229ac13e89d514e631cc0a58a6f087e03743bf895f154210b421a82b905320b1406b8ae115ce027c526848706560d0419e80e70f4e0f5c0a9825907522f8a06bc0d70f422a1c59c8221045208ec65e812081bb29dc67e828f109a02ec21f82e314f229ac13e89d514e60d64639814b0b162a84216843505321ea45e98ae7016e30cc07080dd034a31da2c5ca7701760a3c5378ccd164a28e445988ad11362b44140858900b60f0c38b85530b1608cc3984ccd8c3a29dc67e828f109a0dc46ef80bb0c022754539835918e63b740a58a6f1d5e33240ea4a4d949a2a1c1148120997b1c9c4b0c0a5092d257e3bf87f119c6333447f85eb1212132c1e18af1092e32f44af89610e2133363f88d05199a02942f288d1185a21220eacda71b26337c63e8a45017a002c31e873514d62444604810d0db2322466c8ced1a061cec70f8d0b03a917c66cd85b705f61d1c2f84d098eee1c62103c77f0b3614944d989bd136e081c48488ff0bb6341e45f8496840f1dfc3f88d05199a17643148849040e1662639c88311020b646394d058996333266eccdd14dd338e45887d519c5340627c85bc99fb29f45378cf7941e327a679ccd30965327e53e8a3103a1323e43d887f14721f545b14c7393f226a200dc01b18e52dfe5928b7e98e7006400e86bc987737243a34397972618f453742c7872e0b1a2f8c387067217c461d4c679b3a16dc6d78747193e2fa2321cd931792124c5dd8a411c0213043aa87971cf202e45818ab10c852d4e53786e716a53106043866296a718f45c949f1904226ca4f3cc81071522d66c9861d1b3637243a38c4e8def37d46c986f7179231043a946f79b262f242498bbb148238043cb86f681ef064c07b451598ce26a2259cda719be364c5a943998f7a20920a5ca6d13ce0a3c539877d14ee1a3445a814b14fa0e64256835502e2050c2928180873327c47388a79051e29cc1ac8a6d0efa33cc53689e718e629b43be84b31bea18746d38d9318fa291405e800b191e3264536868d0a2a302408686d30dca336411e8cdf19da241439d87451d5e1df40a58edd1c3e29ac6858c93153e36cc6e48747073133ce67e8a6e98e71df453782cb19ee10fa1ccca6f199233c41cc49f186b229b44f38b06829724b40a543999b2631cc1cc42118e22084438c44b3916612ca285c29304c90e6630e8dc91b4e36bc6438bbb1c021d543cb83891b263a145818c4f07323a6c74e84c113160fc4520850b19e6124e6d3861d18190bc66d3861d0e8a36cc6e487470e9e02e4178414b946229b432a849313e2052c108c1970421218e3918ca090c321844314cfd8c0233da600c28d180133ee51f8b7499f3239c64a4cf784fe2dd2171ca7705c533d647684f510492dae5208b6a99e714641c54cf199a62afa62bcc33048121ae05d8b8a842325c4108886b04b50e2e66f8c5686ef0e2c1bb428f86b20a3a675c0990239339e248847099cb02943ab4ce38ad61dfc57885890e2d0cfe19f8a6a99c31dc46f488991c062ad23c1c78314e521be4378a6e8a1f0f0c2874cdd8aaa1d8c5ea4649890a283c5e743438efa1922178cb9b05e10cfe7048e0b121a0cfc1a182210fba1af2663ccc7183d))) (q (q (ReplayFast.packedGroup 6 0x17c237ec099022d070e0bd87a7038515362a68bfc8dc72454371825a8cef287433b46338c66308237bc65314c119de53c89c90ced0ade53e8a0f056d1bce46c80e08ddf1da425a46d797561aa235acb1514f9074e0e982588d6719b4358465b81821ac21d6c54b022906161d683ab15f1060e0c281828c8701fc0468a708be3196435a82e687370e6c2dbc8dd1911163e02c822b183114563bb867c886f211441f8340877f123454343bd88460d721cdc6d919122504372438d878e2a021bfcdf514821e5c260839b0de50df64728e9a86a701642488c85014621e433641838306090219fc05910be0b6a19ec76103510bbe4dc891b17c10b166648cd30dfa29ba161c935143d0ade32d8b310a010ace0918b1a840f02ec11580a314b106a63548b010cf906661ba89fd0d9906465a08a6e829733fc1bf40ef85b23312011c02314dd032660f8c1d026e0d4a05bc2c518ea239a01cc9c108521bbc4d9402393aa29cc0a581a908662c1c7388a790c7a337c63e8a45017a332466b8ced1a060cf40648a771a16324c53589110bc61b646448cd3157e3114560800b0e6a0e3c2528ad5056631cc76e8e851d5e10b40778023154210cc4ea81a502f205f40bb89a91266083428582bf18ad008e01189c1085226cc4d68d93041a1a3434b8d9b154a32041d285b71b6a387c0b78171071637d439f8bc90e8e2fa474d8e9d07de262c4c1898d1312255c4ac82b70e221c5411987770f021c8c44b858f168a211c04c8a96804718f466f8c7d148a02f46648cd719da340c19e80c914ee342c6498a6b029624442f186d91912334c55f8c451582275453981a9086600e46258c81071636742db800b0e6a0e3c6da873f0e8e2bd464882b315aa039c1d28e1f160e39c453c84a518e63b747428eaf085a03bc16582d315b6064422a83b5076e31d45b0866d048230c417780231b26377c47780b6832337d460485550ec623b45f98e7114f2332431e8cdd17fe1c843918c35198e0bec6438be909ba2d1427c8099152616e413f861115bd02de5e48c8c8073052c0d4842d019203bc4ea8a7308662c1c53c833d14ee129419f863d19be31f452280bd1992335c6768d031a16324c53589110bc61b646448cd3157e3114560800b0e6a0e3c56a82b318e63b747428eaf15420b2c16182d315b61d0c21b8d93007239c453c863d19be31f452280bd1992335c6768d031a16324c53589110bc61b646448cd3157e3114560868d0d2e32041d2838b1bea387c6ce85b70e8e1d3c05c8bc917762fa47008e9b1d3a1e5c4c5898d16062ac44ef8e790982384c6fe8de91bbe2234447837108f60e345ab86c3039205546214039935202ec499820d057e1e8405b8b5b007208cc0cc814f0cfa1dd40c841b1926626a20d4cda70c3a29ac0a5891118fa06a45f983850db2322466f8a45017a33646768905001608f45378cc919a62afc1bf838f0e8a2754539833d056603242018d0b189631146408ac107162c1c53789d508062bd46048c4b1922342c6648c731dba39c4742861d1b6637246ce8daf190e2eec3a380e70c7a2fcc7578c8f1bea387c6338e011d363a743aa87971316263405c8b030b8e2ac438e89df0f162daa0d4ca73067a0acc0648403029606a46d3861d14d6244463e8a4513aa27044d6868d192232646448cdf017a33646768905001608f46858c93071e1d1456981b10d2e0e946fa8e1f18e63b747578a6f1992178c6698c81157e0e2c6228d9d158216dc6d78747190e2eec70087550f2e2c0c1ce8b0714f239c42148ab11b26277c2498b6a8353275406484030be203244ea8a7314de100c15981a91bea2c9443d887f116222bc45988ad05b2214c4d689a90b1226f438b87150eee1e043598958835303244ea8403160e39c4537863d19be31f452280bd1992335c6768d03067a032453b8d0b192629ac0a589110bc61b646448cd3157e31145608da70c3a002c39a838f0e8a387c4ea8a730566100c6398edd0c861b5c7428e711b4e1874537863d19be31f452280bd1992335c6768d0300161cd419e80c914ee342c649838f0e8a129470f89d514e60acc2018c731dba3abc0778a6b029624440b8827f040e302408686d91912334c55f8c4506fa0e2c6338e9b17f206a41df83bd02fa14520d4c0c901de052c535858317f21e840d446d79002279a321c61d1b4e36cc6e487471d0a29bc7578a6b1b3a319c6d78e9b1d3a321c4c6898b07e62eec36b8e010ea21e5c05c8b031562277c73c84c11482384c2498dfd1b2637a41ba8ddf111a223c23d838d0d861b140aa87750a2a05f45da45f194f22c1a2f1c10d18122bd21c6c47b1d363a741f98723112e2d140018c4086fb04346408c4a86a72b8c4948cc6868325cc584896e867b0acc53e8b27193d0ace62c80c8854b28e446b40d7854a0acc1b140c993aa29cc06b80c9051e0d644e0887f10f62a920eaca9f10d903260a581d519fa0d6405380d71382032475789d514e629ac63989b3123629e421484271266246c53c8bd31dba10d46fa8a6b122229bc6648cc71b26337c63e8a45017a002c31e873519ae33b4681873b1c3e29ac1658adb0bc60cf421f8bf3181209fc6858b7502820e341be8c930efa1b9454f8c9116b21d0c1a985f0867b1dfc3f885e301ce165c292816f099507561ac80a713aa035c4e08a731366) (ReplayFast.packedGroup 6 0x1fc446882e117b92a8651c87d512d506fe53681bf1542070257dca6f199233c2327c64f0efa225c57d45019246140267fc4b514e533f65378a0f0aaa1b1267dca7506e2280267cc29d17551e763ce8a7c9547110c5514cef90e60f0a3cec79d0a032834280425d8aee2fc2048c08101220972675c48508f61ad2671c04d0231334600287a6999b0b0414d4cc7962e20aa65ec42b08622a1a275c4eb0a6532e65378ca58a9e28b2651c85d0791326e53b8c8f852e10fa646c2410cc22f1a63bca4b04812c9e24284510d09238642e88e0933b267453b439593aa0e5244cc7a1077a29aa3aacde91c061d5405c8771164e2262637c92d18cf27544d440f981fa03e4556c92d118327544344865945e1a0a31ccc870c7221946dd44a38ac6128c460497587861fbc3268974942f13044ecc4df1c25271e53586930d1a064c3d68a6c856313fc158882a91871244051822b015a045c03282588fd3073435f476b94762caa348c8ed142e271c3b586908fcb1d8c3f4473d8f4229aa1ebc9e107ad131e07983e6880f15245d643d79212131a1e6c7d70faa2ab21dfca6f000a0fac1eb840702aa1cf436043b184fe2e2a0b5c1f112e1033e06786810d1a29b45358693083e03dc53a8a7702d6269423d8a7d169628c2110c487077d05ae1b889ba819f033c53a40f794d6054c0e2865c819f29dc1b8868114d6107c4cd86930d1a29b40e4801b0cba0ec40a780cf0d0229ac349841f0d1a29b40e4865d029e29dc01e89a5090a1f9407b816b05b200040608a46819f230c06784ab086210544ec8b8a819f08841118a77083e041421583cd019e291a461c37113de0c2c04180cf049e1e7c0248240879b0dc43a0830304ae0f34461885f15db20b45764c0794fa282c6034ac794fa27962218578828327940a08a6a8adb19d435486ab14da08cc02c82e70ada05f45354545888a151219bc337194602f45228c7d18f62b1c652463b8c7629da25bc4b714ed2cf659e8a788f531d8c53746f38bf21bca0c2c18514e91cae07d87a88ae7060c39544398ae610e221dc43b14e531664f38a7282d305a453546ef8dde29ca610ccfb14e5143e089850e847704f411d438d82120e32608cc2114dd0d2e085834a902b03e440a4b45968a29da2e6c23f0b9903ce0798a6c83b3247c0ec4b25923e2c9219ec33d14e51a2e3458cd0877b0a1c1de4039884600e251bc87f146d270e4e18a78973f2e7c5394c0b90f6302a594c87d1821140653e86851652140257dcafb0e3117a611985e880af0a6402b41a9835229ca161c88105850cee504833a8e7321fc39c456790fe159a62aca77095a0a345664c4f81fa042c53e8527945e149a621ca7318831d8c0d44c35901e364a40cc9cb1031109e21381048a8708ac2a14c2793aa2fc2612c3e7155930663018c548a87028c01a41df8a86077a0c4c18914d5163651d858c97fb095c412499d8f3e26725fcc44513d30ebc43344c594d626fc27e84c483af29e473781d6938b3a1473d89c51d1e3aa4483434b94d60d2c4df89e897d30dbc1b38b3890d729dc4354be3901a0f0c404819c967b30bc59e825883af39e4742853703ad2f865378a0d0fed2da65b48a6e977b225c53749e98c5a27a25dac059079d2e1e53a837101060c0a5b5c3c3185221da576caed10512da62a78656902b0b6440a43f793aa0fda06ec0dd14e51ace53b86b2808b06fc02282e694b329644d64b618be206e656181b896b724cc1d78b5993aa26ba5abc27f0d612d561998306968b0dc43664b418cb20b9a1cdc39b0c312c2e585824080fb020c03e445793aa115a598ce030eaa02e43b886fb06ee1c3437c8b279d4e3a4c5588b0311ab137c70b454d8a9a29ba364c485141a2f3a2e1c6c90b8616f416088f506051a3e3478a72919f233c46a8a8888cf28ec5198466964b1ecc5404439887231121bfc77106fd2c6e3eb87c0962b0b041814031808e00c408b4a85950a29ba584c793034503ce0e28b0881e303c4079818c9613056c0df4b0194f2107c57ccb6914f12b460918cea918f090c3ce8631118d2afe539875d0eee1aaa54bc7a714e1068e7428e7b1d1e271475481a2918b2104462825a94b32cbc4d5406580da0194192439b8e2629b46488c99073529466698cef1209293600f801901320f9c19248bb917629e221cc3850e2632646448cd50bba10e45374a1f984e29aa401c09f015910ee401843a93cf0b64354455191da15424afcc1f0dcd256640685bc8573369c56082b8869f1e7c1a78957813e1d5a4a0c85d161924a60ca849691cb048c61248d982aa210246bc09d1971197632e8a6a8317037c071818a916f37d4627472b84821e7c23c4665814a045a2e6c72b0e51157e05285cd017604ac3ab44bd9b26124a0efc55f097907663e887f283a7328c65281df14d6199453681d903a517a605285e902290ece5288a7c810b01e40428a70876310341d983b1081229dc06088b6915f275445748b587ce2a621e2c3c50f5a063a458ca6b07ce1eb45c348af8faa223e481884890f3270420f8b6690db29dc14b8baa8f431e8414b8a768cef19dc53c439993920e623d0c7a119f9211647684fd0b7120fe53b84ad12c51e361d2878c900301fc03c83dc811302241ec430d86920c323d4c3c716991e8653b84ad0d021da436b471d80b2152c08c45f18466)) (q (ReplayFast.packedGroup 6 0x29e423d83af088a28fc3e8841b14ee0ec41b3836f04fe10fc14e85930b2a0f1c2c88a3106620ccc17482ed0026117418a8ab90eae060c0e7808507b5004e0728a75082e29dc1d882e906660cc453c847b075e11144368a3f0fa2106c1b3836f11ea09fc21f8cb10b2616541e38e1f15fe16446f08a3114de004c221831913461d5c0e783db06660cbc32c86550c9a021402e817b030e0ff40aa8a6b0842022427e82590d5a000c09b8865088d004e6c98a7908f611141d78d0b0a8a29bc31e8cdf17e60e1438980bd1992335c6768d0319262a7c005873509420ba419983311ce21f441b3836f078e302426f8df5116a1954648839b19a60114009834f039e02140bd8a3514d631ec369851905e1011632a8659053a1e7c0c1806f07b20fd402248b5878e10be3e883db93aa25a20e7ca7913aa0fd465e897307c204cc61740858caa1964022405d87b20f6c1fe83f500ba29c2022ca71008a08c40e740458cb219540428044883729dc0728a75088a09fc21f85930b2a0f1c5188a6d0caa278c20d8a3f085d1a1e2218d2a883729b432a83c7088a042c136879f14de231c53c83af08f61a1c0f68ce6882f039453a844504fe27ca196c32f154d049e5368a7914ea22d454c8331065a049c238806f00e20f641ed841b191a01141148231082d32363e888cc824f29e424683150eae049c1d48417011123361f9873793aa0d02343ca6d13c619543be81970d0e07ca0b8c431059d03965378a0f01ca05c44d340e581ca16520d6c79111990396222827f193610fc53b82c304860f1c136879f013e2e2c53782c311ea283c13f859115fe155467e81910e3e16240d6843b14da1d5c1d68acf13aa039402d8781109e1f2c4e587650e6e183c59a417f82fe3232657c05919090bae53b827f088a0ec421f82ed05d60a7c4118caf08e134ae0ec8a7894970dc4686481d94ee0d8452588e68e370f0c295881c8aff28742bf41f583c607d438d4d298216110c1c649d99bea27aa48fcde114ea1e444ec479b923e1e6a4fcc9f91091349e27c86eb0b71067627e819c8fe31dfc3f84be790ba2f9a2a8c3a50aa11f6604c80650ead005e00b800f002629f42ac87d89a1323b44a043498a56342421e434786920d1c59c4d25851a12b420a499980b212c2042c643010a0f6a2e0c9990b81348e13f83549397272c4db89b490fb21f423441b983720b9a690c2af06c5075e742877103ad19ce2428672976710f45764b2194de28644bf4aab82f62aaa158c257056117ae5908a6c8bcb10a43408a6a878317942f583c08e8729f42348933075e319a39fc73f0e862ecc6d94d1f99922942162cc8b1812043430c82c519023132351c7d5011a1a8a68ec7390f1907de0fb81ff0229322e539877f0b2229bc6454729870a1b4a11dc7630aaa287411d45cd81ca0462295c85b10b21734295872892f716345b44953878630a44a940f1953229d453588b50f5a03c40c648b58042007445a8a748f7329e43dc897b0d31346e2c484969a33261c12d4d059282217427c8d04831b29ac03583030f4e03b40c64afb94ee1e7c30d48b995f622e2194c0ab015e0ca257dc7c315f5345e64c8c889a2b342c64946998d3229e2162c2c511710e9e25683a6965f1e0445f496d91ce2d123ecca7d095a1f624b5c96d165e25aa4b3c4fd12cd344e6768d029a23369c64ec61d1939336e53787630a9218d433c4cb582ae07022e2c5550b89328e66d8a6e8a2f145c4654c49946216725d0c7ef06812dc653c891b0fde096c3dc8b7096c728ec24886849643056c0e281be961705540c4450d8a1a328a465c76311952c1612187b315d910862108a6a93f30564429497d8ec632e212fc64d12fa246c4b64247848e097a370c1cd0dc229aa351ca390e722d8a21ac435059d1a6634c8b050d45248634a89208a03140453e444d94761132282ca6b085227e4535404594da0f9c022804d0862073c28249f98fba1eb41f3803f03250fee47683fa93ef0f1c12187d10d7220145784943808a096248ac9350fa2252a465c54f175921962a7825a8d3701345d04519828214642fecae3122a31240e9454d88f6339a285c24f0a1514be1e38864890710741ac8414884313f434d426189ea2c62124c24904c1106653787610a990ef6121868a867f095c0aa89430bfa29e215eca7908f630bc0e183df02a609620e1ca7904a632d2058c44514ee0a5c5d5810f016229aa087ca73016b1a0429740b19a22111453b829706c623d464d80c5018e1564539817b08660ef402c835d10ce10642108a79016229dc2228c9b018a031c2ac829710ce29e42198bab13ee1f5c689865913aa2caa058c2db067e02c424180b51196121c246822114ea2fa411483d2816303140638559052e11144338a79077a016421989f905b60cfc61388cb057a1a5c34a8a7504ae1ecc1218443149a2c2c5908329064211c4058810f038534466888a6c9a2729cc53787630ad9070e03881c29a23111464d827f1a1f2dbc5374b21910e220c5908a749a1b29d423d89ba96ab29d40438b549a0b2c5c4134cf1810a172c1f34c3f94e60cf6340833c8c7336bc64386391b791b6e6648a6f0db62f762f18c8089ef1de461f41d79d26075a132ca6d0f5a06fa126cae70482093413241978e32065c388439989ee0e62046c92f18150176046805c85c3) (ReplayFast.packedGroup 6 0x130200ac32d14e9004e00a8a75002627544968a3118e62a3c53740158026011451f8a770fa200540098ab714f211ec49689d504fe2c3c535818114da2d9c4e08c6f0e9603e4019846108b60d042668049008e205c02e8d290d7207240e28a4d13ea096459e800511b2250412d405d8fa2004c637892d13aa2c3c535869316ce270440b86b913ea169c27f816c808f09fc01984610092004c4ea87d1125a2adc53c84cd076e116c23282c3002a31bc5878a6b0d2606045368b6713821d343a58a31008e000c42e882b04ae017407b8a4a80bb000c1db827f0b2210fc02e82c10b7218440a48757109e027c591405d88f62ae41828ae7005222c2023c27f00920004299804716ee164461b8be50482182c02e8ab8808f04bc0238081014a15842b181950eae02b418785b881031c5c5de405d858216e2024c8f50d5d011e0b9819f0e2d00ce00a8013156e09fc637892d13aa2c3c535818114da2d9c4e0874d0e9628c401982c10b2216a42d585a7008e000c2a1805d0a8601240b983c304690176024882b02e61ebc11a825a808f0b0c53c847b008e095c10c40478fa2053441540338b22004c49689d504fe2d9c4e08b0f14d62adc3e882eb058629e46378693030229b43a583410066239407b86bd06e234343d38a9b00062a2c537805d05f100ce3e88013125a275451889690cb20d0402380151b2609fc6378d0b0302324419b8b0f059a3364604810d1902335430f8c93153e2d9c4e08a6b156e0bac005823d094229e423d869314da1d2c07c8081008e00040848015002609fc637892d13aa2c3c53586930e9a1d2c518846308b203c4072803281031abc47a829115f22f1c53782f908ba1624158808085231abc47a843f1c3e24b44ea8b6713822c3c53587d105d60b0c6f0800114f211ec637869309be09045918c370052337c1488915010227d4243848d17d205b2148ce71161e29ac7578c6501b205545378cc90a8e0cc431e8df505e108d64688a6e843302245ca414d8682133448b82bc80931f444ea84cf09d61c5a019c241084a2adc53c847b16ce26f4496881918de27545878a6b0d26060453689c100a630dc024803309fe16e40a6822f046a29e423d8b0f14d620d41588c6502aa29bc36088bf04321f6415e8436846b08d43e889d503420a444a683c2852313fc415884f0f5e05245de42358e32125c32680a5032a0a44299414d89fe1f445b389bd125a2754004814d10560ac442a87af18ca05240aa823514dd011e009892d04fe06044ea8b0f181204346408b67138229ac55b87d105d631bc3498a6d0e9628c404f80470eae118c22e81ed19be004c49689d5161e2d9c4e0818114da31bc5358693156e29e43e882eb061e29bc3a58341067e1c9417c433f84fe29bc31e8cc9002a364c0098c6f1a1624b40c08c91066e275458782cd19b2335430f8c93153e0b0c6f0800b047a128455b8e7116ce26f440c874d0e9603e402284df1d5e387c21f86af11ea0cfc221838d0432205c65f433f9bea31d416482f0861f03dc1d442f98d821b1419f89f50d710bae53c847b03860d02148c6110ead08d644b86c0829b1c6c295892881e328c4009892d04fe31bc3a5818113aa2c3c53586930212118c07280151b262adc6858b67138203e4757859114f20b0c23d834d0e5a118c3e882cd192229b46048047021a32041618de1066e002c66c823d0942335430f8c93153e1cfc2698c0914f211ec1a6872d1c3e11640008e710c3a29ac4888c7d09be09044738c370052369c66f8bbf1b6631145378cc9071637246cd863d1792124c5cd8de9123e1d4470188d5098202e458183911cf23a543c38081061603c44588bf3044e188458440e582a2053432c89d2810329ac12b89151a5227d43ec87a702d9011e535809f01221d5c3d38047057a25ca023ca6f0006298c023815515161b0402ec9f51346225a00ac013156e29e423d892d13aa09fc5878a6b030229b45b389c118de1d2c410881f04aa29dc1a2803b05161804231846115f20224120826b013e005455c886905820b0c2c885b90c2e04dc3ab404593aa2b52009c27f088a039453a85930b2a32c453b843f078e0ec447a801304da194c3cf8a6f14c229ac1488a79075e11ec20f89d500ba0be4174830f008901761ec81550c49004e53b844504fe10fc14f829d01ca29d42ca8a3f0026124405182eb0f8615143438324802728fc009844519620ec447a81d913ea0fd2009c013147e039453a8a7908f609fc51884170b2a2bfc2228cb114ee10fc2c983c710da0ec402e86590c9a05fc18282c10fa223d41fe82010f5e02044e0841f14d613f424485b9104e08d442e83c309d6065430384970f0228143018a6e81030b0453c847b075e0f641f089d502aa106c160808114de1b04431897288371e7c5808a6b14de1b0427e8589112e2f142dc43fd94f211ec1d787d10d7227d417683d917810a4657f829119722f842d383c3198e254a1fac7b312822bfc3fb8cb907ea169c29943f58f66250457f8a2d0fee21da198ca6f0d82162444b8bdb11c505fe53c88f504ae245417c8d2913ea01140bf82ed9382107c5af8824808b027c0228ab882ff29e44ea8941053e0a743cf817f14f20ebc0378b6907be151c12d417f82fe29ac5b483c311a501762c98595078e28c4217404588ba0c92009c0e514ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc442e8857088a02143e1854c810b29cc518877f198629ba02fca7702da111402f829f087d017e46c88d314ee07640b6817f122a1f4449a86b9146229e41618a7508f60ebc222800114e6004c02f8183030e05ec5c38a6b09fa1da40b281e918b62df202fc44502da10fc222816d14e6004c46c81d914f20b0c53a805f1382107c53584fd0ed204244f982e880bf234c0b68a7311b229dc0ec817f122a1f4449a8a3114f20b0c53a847b075e0f641f089d507b625cc0d687a906be29e41f783e9088a29cc00982c314ea11ec1d7893500be049c037814f08e229ac246831f062e13f43ab830b0b860dbc61c405f94f20fbc51882c314ea24d43e8800101fa042c1208173013e02443ab805f06060c141b3836f0666073c042435f888a234c0ec8a79075e05b446c82c314ea0004539847b126a1f4451889d512e61ea40d68a7702fe24541af81270a550d7e53a8a79075e11ec1ec83e102aa29cc009828915f20904048805f0606004c22e806f149a29bc1a78ca105db182c465416594d613f42e182e91382204c1ec819d02aa14cc0b2837e85d313f41748048821303f408484b9093a139a174c19d0a4502461208c6d013e024416087571942182c5d6417f94e627543d4893514621f444b48659099a25cc53c82c314ea1114100835f11ea0bb44a089f508f60ebc46282c314ea111407e835f087e28c449a82e902fd23161ec83e102aa151c46248d994ee11140b6828d087d05b6518816d03b229e41618a7508f629dc5398a310026000433683af126a1f44537876311b229cc5378013071523665358b01029e107c4ea8257122a0f7c4fa86ab15ae2da43c08737099a151c4c1898904b6273c4a041d98fa2076410088d913aa26e4482885d122d241646c89b913aa076410089f5146224d43e88aed120a25d248bc917109d24a63c08b74922f051c414490594de2da43b18a7291b307641fa8c5514e9235e0008c9482db29bc62a8a75126a03f4085816c91a729b4539849f8026343a0d6ca31093d01ee0d6891e80f301ec03c818e8d1f27bc53b45f38d8a19e42f98bac830f061c3478a6c910b108c692443b887629b23afcdf514811c5e53e888513f51b6661d81bb0db10de62c8875f06f10fb637a86ed0375086e10d83ed125519ee6068d930cf61bd45e48abc8be31c5c2f88714918f04946714839907220b2372c8f718650e161c28c890dca2b2439441b9837229b245fca6f16da18f245ac76715150d1e1a387a68eeb1dd45854513851a144c433ca79156d144e53989fd10ca0a1414689d504d60a2c060886713fa0a2c060828d0d2e0a144ea8a59101e144c3eb87d516e5219e29289b3101e219c43bc08d01dd219e5b987d715e2213c02d87fd10cd144e578884f00b6144c433c8d714d9219653a825508f62e1a431cb5114e5218664488dd021920561c88cb2803b00741318c248fef180c26886848f1721d446e81408f0708ac52d465b8cb629da3a5c1c9038a026a3a3ca6f199218f4679473f94ee12b40c180c5087d1cf602c81148e57218444b472594021cb4034825881672e4404480b28e3723bc3bc86fb06ee1c3437c8ea71d0a3a4a38ccce9029504360868c890dca2b24631455794ea1ef450e8b7f0aad1c4e6048564891318b4328823d086e12221dfc3bf14f11bb66e58b9a8dbb372c5dd46d99b961d1a369cdc917750ce619c878a8d5b2b0439f469d958236d2343ca9f0e7d19ee54f8db4866f0cdc66c400b866e002a05ec0bd19ad194605e8cd88c5b02f4005414182821b72312c14119a90e161c286d88c470e14389410d821a1b62267c9c9099d01360268a6c8c431a044e3452f8a5e29f230cc491199d0a0e4b68a76849b0a0c12642f585ea29ca0f0c55903c10cfe49b833e8c0f24bc5404235945608d2176c41d05d915fe2bf8a748bc72aac53645db933229b21d3c3a714f9176650c8aa88aeb246c613456199f229da287c1110a1d106e20d8a7c87170e2c539454190fe15022a2c0fd1a510d2e07e881481ff03fc1a544cf8c6e1fbc3de8a1d12a910be12b8482882f1a044df8a58873712b460042f58b2a2a420eecd0b19220cdc66f81dd0bc60bd41cd8416882329cc2a2841119220cdc2b0839b085e336468584ce8ac3043419e8c088a8b1044223452b970e0902223cc91066e0b342178d0b05ea324c5ee84468a33221c562441194e614643b084110ef9146663e8a45017a29cc685868d0f0618642178cd9099f0bd46498d1e8913324c17a4417882e324a232c10d0e25111e66c8cd50c3d10de66f863d1a2510d607f867b0c5a1caa217c00b19b208f2210c44313f5106e49683b2882f3364676890483c329f44998661189229e20eeccdf00161cd411e863d1996335a0edc1e103b6077464b43fd923a2d8a1faca731102220c0098c590f5101362e5804d02ee05e462b40658132019408b439794de1554542438d8bc20e5a1c5c76118090dfe34e8a6a867f194453343318f7e1bb45a6432d8aea148418842f9828e2ec2178ca6d046619645b042eb8afa239a167ca77050a0d12148c8670e7908d64f08008843308c421a419f80b2235a0b9c26b078e1f5412184431816252c5c3416d94162a3a0a6cc0d06fd03c62ed85d910910396118848d09520b3a040ca77094a0dbc357405d95c6089c31185c6808f01cc12c403393b2) (q (ReplayFast.packedGroup 6 0x1aec53b802d14ea2de45a88a6b01ae004c53c8879125a27546198763029a2d9c0298275038a054c5f181c1031e28c432c807f10020ac44e983df03ce1524006405380b608cc35d8a77005a29d45bc8b5114d6053434a814501ae24b44ea8a7908f61d8c068814902620c4428d83a314622f5c0b5811b04a60cbc18282c100a505ae383861912d1034606b801314ea11ec1198763175a05fc1608aad1462274c32c82f1038203443d681c703920c144c7825704a60d9c1b7854504b20884032414d8d2a051435d8a77005a29d45bc8b5114d6004c53c892d13aa0f8400782d90a9205fc0a483110a360e8c3b18a3100a5046e12c818b0d35035e0be817b18dd00be53b802d14ea1ed41468ab714ee016c1198c33005a29d43da89fd04da0a9c14582a301ae0db46588b790d761d8c53c802f14d625140a783d5176e1e8c1f386171402263c2428bad0d5205240a281ee805f32c4087402d8bda23b43638147005a15543b1891b05361cc2016cbb914f20fd453b805b0d761b1c47681470466130c07383110a360e8c01684851d0a1e042aa8763175a286c29c8a151dba2fcc3bb863d1ce2324460484651932218419b850918fa318c535891118d6187c005823d1c3e33243b9814b071e00bc4998525179e28dc1628cdf1bea1ab443a8d0b13fe2e4c7578d9d0d3a1b6408d88b6805f0fd453b8a79090a286c11985550ec6130c5d687810a1229ac619802f018e1aa457386950b1a2754029402f94ee30cc08c843f0c262064202879f053e00bc588411b8eb20e7c2f382fb1b2630744218429050a18542e68d2119b9014e5eb86c1036605ac189402f80e206e2016c23314ee15543b185090cf221bc18980298d2a1aa2006cae7075e24cc5878181059a32443b183b7001a239c6d3802d005e27f44d989bd0e5e39c440d8ad3135218741da89451d5e2b8411985e90e9a111c3a2849d0ec600b401789330fa211c43e88a6b007618746d38c7d148a1944685874d0e92364c4888053046624cc5f9872918d6187c6498b831876139c5f987d1005229ac01d861d1b4e342c6c9891118fa3a1449982c10aaa153c53a8de109be1bd43a883c511ea046c70f84f90b62203440b80b909ba307c57888530d72302461b88ad0872337c6fa8d9b0dce2d4c70086390299046e3e8874d0e92014c11985bd03fa175408c86150c22046a273cbad03fa175408c86150c22182c3c08341151214a468c449d85b221c42738491186e333c24e44e78efe1e041e7811909722eb401b86110c16289c5a382810cb2139a1fac3f518351b1e3a685750eca016c119827f05fe1ddc3c0874d0b2a164c29289cb09861aec21f85e9023223b42aa8763166a1b1c2068c668d8f184c30788450622146c1d1879d17721d342ca85930a4a1d8c2c6828106620c4c36387308f3b1554362873193aa2f5a381c805136504c604c8131022d0fb634e83ec8dfb23b409340339db6378453a8de91c0623545988b031ce20e7440a879d0065142627e88ed1096049c05d873089870354426448197ae062a1eac1c51969074e39286fc8317029404c85090e2904fe6048c1d022e2d4c04c81d281c329ac20f8a7d02f61aec119876300b6046417f83cf0bd228c40c58a75148e2e2c47a86c30e0607041ea86590e2a2f5c44b8589000a130c415813f09fe0f1c03c80e102fd062e53e8775168619bc0c580e6843729d409c813718720414245821b09021c923dacacd14ed07663b881d88f532acc61e477591060ada337c3c70cdd1d5653a8de10ea91c2e385870716551bb638587070c322caa0a3c149028e049a23ac233079e0bfc08c85e90f4e001451c86ec82e329f453a836702e2138423a8a79199a0c12381c233079e0bfc08c85e90f4e001451886ed8502096c17646db9bea37846c9868709a61d3c7428da717061bd47008e1716060e7440a84c113b2321c6d78d9b1a162db22e6c8970e061bfc597898112d5035606a85cc847320644d9896912de26f411c46c382923402320c3b715f1167653e891d0b39088e53a80ed04460c222e7ca5d0d8112be2c48bd7132a2bb2111ca1f044604120f7c2c101da07bc33c8bad0626173c25786408bdf29d412a847b061512c60bd84b0895f12bc18845c594ea095423d83028af709fc1d6454d97e6257a196c1950c220cb42b7452b9dba004c76d4523920223ec68345098cb231a2273c25b19a2070225cc2330efe046407b8471118e1f2c0c580db19f6055447686791822222c4a0449d8bde1ed2238c2330efe1b4408c86c102aa062a1e2ca7514d60c241e2830282371e045448533130e0d02057cb3705b102ae3c08777182d029e05580af064d025e4ea8b0f014d01b604b8a9500da046a203ca6f143a0a6c28487750d850f8614b8bf887b727044d6437f888a0d8a1afc57b07ea2812174c3af18a629e2161cab10e3507a62568b7a83b32ad461e407b9ce201ec3c884c11c3239e465641cf8fa227e20d6cd0b14da29ac48882cd18d61b6c45f418786162a6418282c111ea1d8c2dd41839b26179c5e486ed0ea905fe3b1840682e70724028807282db10dc6658a5082cb29dc64a866d12ae239a093c7630b8904264be8a6e8123090c16c8b4c810b29dc2568c9a80bf182c2a785b8801f29dc222805f001e0a7c46b405f8002076402f82c314ea1f4453c83af13aa) (ReplayFast.packedGroup 6 0x2ce43d3848708e605ae1f5832901b102be3a68c23015d049625680e18ec601fe354859500d3164c027c52518cd00ce5358416803f007c04c8069022d008674286bb192230242328c9910c20cdc53b800b10c629ac4888c7d18c631ac30f807f1a16324c223817d0d2a05143a6805b005a29d426f8de1125a0cec53c8e1f04661d8c4ea8021158e37d43bb87811462327c20d8b27140e038405d835117e61cb4019892d14622c9c016872d13aa218c535823301461e0c38386690de61e64027817f155900ce66f8c710d5a134c3a780d108063abc40d8b67139e1b0c5eb818b022e0bb401b84dd183e05fc2de8b531042367462383ed00650386010805b04661aec53b8a79005a01fc3a6886314d605f464f8a0714621e043bb887913aa29d4496876302320bfc2f48115024a0bb4140816b0016103c1a280e082d7206c4e786c302e1034639685cb036e074c12c4069803201a4500404f94ea100c25384ab0b960f4c392844d0ce100864ea8a770016218c535807f02fa1d3402d86bb005a24b453c8233095a114422c8a3102d600841198019003e04c402780d08043008405d83510e5a1e9c0e0865908a6274c4b4817f0fae05242408320804329dc4ea892d00b61aec0058a7910c629ac016807f095a28c40b5887902fa1d3411981190bd20454140812505da00840a48170804328c4119817f01a2274c01086ff031505c65eb825b000a062a092c0f7024a013a03fc05b0d7629dc0058763036628c43b1876d0bd2218c535892d13aa31bc20184ad05e2106c64f8799066233fa027c0bb19f6036c08c402f823229dc61980d501c609c4358402d87ea2ee2005c5ed00fe3b7453e800b03de24444dc802f1b261aec6488c0908ca3264430833714ee00b453a8b7917e6016c11984df1bc2387c3b1861d009e39bc17786811a1631f42238c6318d6187c649868709a62adc48d853713aa1ee474282b118e2366c1f6875101721dc4173883b108612c414b85e315da1b443d683630cb2095c3b5817085df002c2ba42e79bc2364c19b84371926369c5c186f519be3a1429b8a7518c631ac6388d9b1b5e321c6f48e0311aa2c0c5588e931d4e1c3c2e48ea31d1e39e426089d9123e28e425e86cb07890ac64ea86ec809f2adc48d89d502f6013c5f8407f8016248c50681ef122226e40178d930d76324460484651932218419b802d14ea2de45f984df1bc2387c119805b0c3a0ac40058a0d005e29dc0168a7516f201fc64f85750e9a275455b833b124628344dc876307c2003c177854902fe05243c0815f0a7616041a08947105e2bb2158ce6f1d0a2adc29b87e30aea035c3dc869f18fa1d340a286950b8e295468584470c4a10e46fa861f1b36324c34e83ed0d0e30ec70087511c2e02e4581877115623a4c75382b119be327c4d38b530162311c24989d90f1e13043c98e790f2a1612158c9b9141a1a7c05187830cd20ff419282ed07ce000c5b841ef94d618dc144400d814619a434d88c2801729dc02d823318661d8c4ea82b1001605f40bd8945000211c2005c6bb1922002c60484651932218419b823d005e364c02d823314ee00b453a8a79001a29f423d82b1071e10dc39d8cdf1222275430e8e851dba39c45bc8bf309be378470f81ef0e9a1a046858c7d1926318c3438c6b09a631c46cd83ed009e3abc197831d1266132457e80530c762f4c03882e7063507be02d8233005a29e400686bb14ea275453e847b14ee30cc3b187430dae07bc24ecad5135224bc25a44718d522b5451f42e785960b9a027ca7d14ee30cc4d2804e863b3a146f08da71b5e321c3aa8abd1d363a7425e898d13160f1218dc48d14ee2de470f86bb04661d8c02d8363087e079c5f486c3038201c43368a650f820c7418d82b9022e0bb426e432f9222302435d8c9108ca32644308c6318d6016c1198a7714ea29f423d838f18e2378419b861f1926364c6cd83ed001608f4250868709a6337c30e8e851dba2de45f98c3309be387c19783b5076e19b45918119079e11c41768a3915de0ae2197cde11b261aec648800b08ca32644308337047a12844888c6318d6187c649868709a629d453e847b1dba2de45f984df1c3e08cc02d8bd308d211bc51d848d065e11c442182cb05e21362238ce851bc2369c6d78c870eaa2af474d84bd18b6151c1e2c5c716a50cbe1978a76871f29f417f857d0bf5013e270804f075e07bc51d848d090e0cbe1b1843f17d2070432c807112d22c6c33642b194d603fc34089d514d224bc37741ef880a256a006c00d1db60cec738802f1b261aec648800b1812119464c8861066e08f40168a7516f2137c6f08e1f0ec6016c03f8911125a2d4463e8c6318d6187c39d8e8503de1d340a286950a4e342c6fa8c930d0e134c3a780b9065e24b4006805b0ec61aec0168a7514f201fc1198a7703de1d345a8887913aa0cec0178b791866266c07080c70cc21ddc3c0841b193e1214503843d15da095c1008b0107b20b643cf81550a92079c158432f9d5e20643bb8781193e28c43fb8a0711d21b0c19787810e0e1e0c4e9803702fd0cbe6388d9b07da380470b8b0315621edc26e853911950ac63608bfb17ad07be4ea8a77046630cc637841b14621b5c202879f05e209b43cc8cfe8367028c0a6c57b0d5101fe5358b5080a70ed4285400d8ec6004c354805b0466))) (q (q (ReplayFast.packedGroup 6 0x19446c98cdf0c5a18f439a84a1122227547578e7114f229d41b38bf309be3a1451d848d090e2fa41e288d108ca04343288d9319be18b431e873509423abc7388a790c3a3a1402d86590d6e06f40e08c91059608a46318da709d231ac6288873023d024e236846f058a0edc1da8d9b024a1d4405c835714ee016c42181650432062c16481b705760d040498107065604143d6827886af369c18e8daf1922321c58f8de913b2380c1ab43cf98c632a21e2c301032e136418c884315de1d1a13cc3e904f109ee4ea891b12422f441a0827b12c90e3e0058b7486bb27641abce17160631821aac773117d0d1e17d8b1702b10cce2d785a50a990c665268333194d0b9e3b18a6b098a26fc27e896705f6225c12d84970a9e06542dc411f9bc22b94232862d19be18f439a8d9309421d142698eaf1d0a32646448651086e324c5c186f50632047c17d85c7137e1b541738c7d18e22d4c6cd867a86332b946c98eaf09ba096c3aa8967190e31f46d7872906310cde53e8579110e0c1a19ac4ff0ae50cbe51c88d0864b2adc2ba800f05b1067e410819e863704bc28b431998d631fa183ca7d125a313c55642ff82fa0d520acc15916190bee0ac8c2885df04b42b784ca85d71f544ea897303c60c02173c62511ba31aa16eca7d125a293c56342b184fe0b3a154c6950cf909ee5128897092e02942ae8ba117de30b20a5c63d029509c648d8036849b0a5c25689e8833f29d440f836d04aa2c542dd41398cda067c120406b80d623ba059ca7d078e10d4293407994ea0db403c408994f229d423d842904aa0db42f78139050a022416e80b3007e0ad2124c733125e26a20d7ca7d0a5e102c0d7844283a71a5456341a18a9e232c0d0829a83970a5c1ae41b7859632520c5c8e7018a062a0d9c25704aa2bb20c5c061022905c64ea8525136905ae0cf82ea82931e341d28b36828f26e42bb89aa827f1bcc332413b851a319a09cc25508f601aa074c6810dde24bc07441259b360fb208dc6490d8903a64ea8b0e81ab31ac2fe8624819f21ec303407994ea095423d85ef00d60d1a01bc109174100360be81a8801700340058a7d141a327a005ca77001a002c2568ab6805f25dc4bc853b139e1762006c5ed0019008653e868114d621e4496817d067629d43b180cf06e2244c40d87f711d2216413b83350d1e263c07480ed03121af40aa8bcb0e5900360068de114ee002c0108a7d1a161aec6488c0908ca32644308337095a00cc488805b0ec608cc53c802f0d0231f46318c6b0c3e324c223874d006e29d423d83510e5a01e463886ad09a6337c0be801f0f4e070432c8e8501a2275405d8bf31866031c573814509be3abc25484a51dba39c470f861d01aa0bb4577811b08ca326443083371222318c635861f192629e437a83ed196e366c6ce8da71b262d4c216842901922e4208dc75101721dc461e8ea71d262ac45818e171c0237d451c8bed15421494650856902fe036438a814904ae095425740d58c7a24446048c9108ca32644308c6318d631c466f8e8517e60cdc30f8c9314ea137c6f08e7114f2307409f8d9d07da1d4405c80af1bd2380c46a8b3116063a6c74e8aef102a0fcc39188cb0982046c51c89d8815f321c66482fa80f302ec0be87830cd215f4379866d02fe000416c403780b608cc53b83cf14f21d8c35d800b004229f42568033001a00bc3a6811914ea11ec01b82ed15de05f47428de11a16324460484651932218419b89110d0231f46318c6b0c3e324c22382ff18e21ab426985e9028a137c7578edd1ce2387c30e89d5008e1d4405c8771187a3a9c7498ab11606385c7008df514720a041e18079132a1494562817f115a052444d847504b60b3c0e08aed0cb2085c55040798466045418c82ff14721f544ea8a7517da1b4432c818b0382094c23a84f9030d011e37a83ed196e366c6d382cf1b2500de53a80d501c6037c06d8621060d00be256807e801b002c53b802114fa12b401984a9094a1aec02d88ed024a1d340a28695028e0c44290890f005e347453b8a7d1a16324460484651932218419b84ad00662444092868118fa318c635861f1926111c119817d11da1d3405d866b001a31c435684a5095204c46fa876514f20d5c61980c715ce1e0429c85551dba387c3b1803702020bb409d81370c2a04e44858047132a01e44ea827507aa165c12687fa80f3096405680a7089608841f280d8808f1e043b188ed0cd6206c309403793aa18744888c091922119464c88610d0231f46318c6b18e2337c74287810e9a02ec33581fd17be2a4c5f98233186629e40638ae7066e187c649817d1d5e39c460e811716a602946ce869d0db200dc4ca804703b61e9c3a78249017219b43b8814f187a3a9c7498ab11606385c70086f50da6377c62384290bfd011e1e981c10046196412b8b47087a20b421482a904a201e402340379d0a3abc7388a7917ae27c45698d93188e173c2f386dd0c7e1e9c6ef825317a900be34a8d1d046605f41e782ff0f021ddc2f481190d021d34476876514f22754057802f126626540b8866b027604e401b81cb0f4e2ce411088db02d500de1e981c10046196412b8b47087a20b415782a30d6100be1198781023223b42aa876310362b4c5eb8037046629dc01784b8806f19ac5ef813b006e09ec2e7417194f2038c06f81290326) (ReplayFast.packedGroup 6 0x2c0c40a84c10ebe03ae664836a81931c044158897106620ec24b876300b6029406489d50ec626e44df810b0fa2073c42983110b12146c28f83a30a3a15bc096854f06261b02064c2d90299030e53e866e814f001c064838f0b22165413f80070016016c05380c2819b29f45178688819329f467b40c394f223b43008c851a0a041a053c079071e164c2ca800711da002c3b18525019229ac061817b083e0ebc4ea86a31962041417d80a7147e18a4329859712f60842061c38f0b2616544ea80ef071e1644604800700f2032463e810d08ca164c2ca852513aa342c24486a31962364c328843719261a1c53b827f0d5e26cc4e08ab71ce23abc5358e1f0a5623b4742800b00b61ec40ac80cd13aa01e41c785930b2a14943e88341000e16443518cb111da1ec40ac8c09019231f408684651a1612246c98651086e324c3438a7704fe1abc21f89b3138237d455b8e710c3a3abc31e8cdf1c3e14ac742876310760aec165882b01ca13fc2d685a317e6307c3128c711b361a7436c8c7d14d633240a08b930bce0e7c74d8cc1131605cc0998c11018613a40aa80eb0311033607a80cd098609f41718231045213a43a340cd9b4e16446048c7d021a11942448cb10ca2164c2ca85250c7a337c70f852b04fe1554742876317e6033409787230b8e125c31280a5032a12cc08a811d0b7208c411480c309fe13a40758b0b1821029e4ea88ed0ec61ec43e88aed014e0d040f88b5c820b266c56740a794d615543b188250b2e13fc13987230b9e125c66e87a7014a029a07ac12d09ba0b1415c40cd9b26119408686511d0a137412d8ae50f8e31441a08625043e307c2d1882a8193164c2ca84fd137e0fe465883fa80f30e3c2c8827f00b63212023c7750cdd005653e892d008a03e46034007871e0324005804714fa0e3c2ca8593078e29dc518801514ea01e40bd83b106da23d43b18acf07661a1450489d50806001a064cbab071e005453a807902f629dc1d8836d11ea011c53e8a310b2a164c1e3800b0ec6275419d841b159e1014003c99b05b21e6427882010152168c57681cd1066216442d8007046a1fda03cc38f14ee29d400a83b106da23d42c8827f148e011c53e805b190a002c4a785950b260f1c5358435147e04144a08201093100560238a7d00b60e3c2c8827f14ee3214518800b129e337c53a8c0908ca16542c983c71c3e3b6c26f8de11d5e2adc3fe89d516a229e47388c9115a603bc18381dd1696274c5358c7d059a342c3e88df50cb2244406b8c630ca225cc635843718e2324c35684d30e9e02e4064809300f22fcc1b880f7002a26ec3f08c830752231c01e80a901ea033411140c99bea29d42c88e1f1812137c6f08cb11b2604946cd8e01034e0d72049cc1f183a2b8c11385c7065a30bc00284970f4e0964393815302e901e66fa8e1f0b22302476d8de114ea3a145a98d9d07da380470b8b03102a13044ec8c4705623442039ca7d0bee17d43fb40479bc229d4005876300b618741c7827f0b2216542c9852b181229dc70f8465190a020431e8093095a12a40278045189a3abc55b8d0b01d20b6464882cd03ba2754292803314f231f4631865115a626cc488817d08f631ac21b8c7119261ab402384d300e6364c6cd816501920d3439680790b5616b418787e101ee34343ab8003007a02942e784cb0e4614ca03ccd931ce229d426f8751017229e431e8cdf1bc23a1403c40c980b63a141c7827f0b2214ac53b8e1f14ea0204642863d012616542568c4d156e1d8c02280e90066164c29289d515a6013c0be861d1bc2342c6048465059a194421b8c93122231f46488c6318d631c402381dd0d5a134c2548a79136601cc6c98d9b1ce2137c3a880b91d5e337c1b0807997e6069c6f48e03166201ec74d8583019201e20d3cc630c7a069662381839726332443a41659b2639c453a84df0ea202e44888c7d1922342c2568eaf190a337c604861d1bc216bc2d2833317e6307c5c98c471bd2380c03d807999920ce2039ca7508f629dc040825506da1d041a2807913e2207c304872d05820a8415388b1031a01cc08fc1370b71024e02d838f04fe16446428595001632c40248093068e041e13d81090fdd04163b184fd0dee090c29984eb00be339424b409394f229d41c78013012613842468a3b075e2f4c53b827f0b221abc1b389f300922eac658805b190a02042c9859500162754292841307fe10141738b3901520c0410884e50632000c15e40a980b6196435b81bc812729d453c847b1ce20e3c53b827f0b221abc1b389f317e632c46c980491756016c6428cdf18121194316863d0e6a020470f80130a56164c2ca861d09be37840058eaf13aa149417389b3122227044df8d0b18fa12840868651086e324c34384d3012637846c98cdf18121194316863d0e6a128463e810d0ca210dc649868709a6244453a8a7908f639c4742805b02ee05e456180a91812119408686511b26337c316863d0e6a128429289d51ce229e45f98a751d0a28ec1e28487091a37846c98cdf18121194316863d0e6a12840868651086e324c34384d31ce229e453a84df00b61adc3298c910486318c00087d118d609041a08c711866366c0928229034a0c7454382bb04f102a6236846f058a02a46cd8c3319921a741148231034e13a464883cf0305024e0498465021a)) (q (ReplayFast.packedGroup 6 0xed41254157909e30aa090c0bb09ad03b64968a0f06be288c515801f16c600145b380150026081c3dd881b137a10f4544809991fe0f2200fc01f10c501565d685f90241007e0768a7714d6016402a801f10cd015657a8a31125a1d8c0ca817902fa05dc37286a90026090413f8c9f000217a41988a3e803f00b453a8e1f09be37d46f08d0b18fa291462682cd0ca210dc649844714d624446488af51812318c6358c710d5a134c3a780ed0c7a337c757801f04fe004c29582cf02e6364c73881251b3602e40ab401f946200b453a892d1696387c26f8df51bc2342c63e8a45189a0b3432884371926111c535891119222bd46048c6318d631c435684d30e9e03b402c8a770ec63abc35582330f023a1400f80ed15ea016453b87630d5608cc619878114d600b453a8c4d0d522afc02a8a31125a2d2c0298487091a116422d845d16f218ec111814f07aa196410889d5085a25a44b887d7046a0264535831507ce2b74099842714c50266193809915a5007e76d81730836327c7388a09140e02e411f872d003e27543d381b714be364c32c81250f32380462c8e1702de2c0c38a8ab10e463a4c57784f6847f29d426f8de119be37d41b8836d17e6364c0928d9b1c02385c58188151562130474989eb0f0e311c61e8b531d4e0df465542358ba200bc0bf421194ea08441e940559c3e00b453a84df1bea37846858c7d148a31341668651086e324c2238a6b1222324457a8c0918c631ac63886ad09a61d3c076863d19be3abc55b8e710172015413f852b059e364c0928d9b02af380470b80b796062ac44ef8e79098227ac0d24055805a29d426f8df51bc2342c63e8a45189a0b3432884371926111c535891119222bd46048c6318d631c435684d30e9e387c55b8e71017203b43b18a77146224b45a58a4d00b23abc355823318663a1411889d5036e364c0928e011c2e2c0c5588e930f0e08d432c8969153a22f438a872317ae2bbc0018ea707ce30f40ab82831db613e402980b70cda015421282398c22170211ac6ab0466297c1328aaf0f4d06de0db819f08fd08c6119805907a60bc43d689d5153a25a204cc971014a026438a82bd00062f5a111c05914be2f1c5f488e706c908465f480d083e329e4618808883471a3444e40ed81da27544968b0e81db31f45228a6b122200b453a84df1bc227546d380051d5e37d46858c4d15ea324416684471812318c3288c6b086e31c464986ad196e05d42698e010e9e385c0f8886714d61d8c00986a902fa00b453a84df1bea342c63e8a45189a0b343288437192637846d3891115ea30246488c6318d631c465b81751c02385c22386ad09a61d3c518892d0c7a337c7578b4b14ee2adc73883891d0a387c5818ab11d261e1c0d18a7504aa1d041b6830b0a0a03b40cf8b668347364c30e8d9b1b5e321c4f584c103461e4c3c78205897a060a0f8cedb02e6327c7388a09140e0e2470f8b031562277c73c84c113d607c42c98b67155a1f444278c351b3632720f8cd0b189a0b34535891115ea302463e8c9118c631ac638863d19be2dd456b8781107a321c6d781cf9b3a060a0e6cd9d193906f63ae8514803b007412c41b7850a29d41ba8a6b0852244c07b825505a1069e19487a6832b05f4567413799be18f409b40bf94ee27cc05f8afa82eb187437a417394fa28c42ce40f5943a1d8431b8419108203d20b2c5b7070905666358d0b18e105366c98c470bce1b720a2c32f0bd20a020a1ce7b1d2a050676e89c4826f1b9c6858b92823f194468f8d14823b134c09287510172338208aca7706ea144c25b40c1818231da085c6e1089103d63fa84ce81df172438783f51db903262b187230be1030e1028209037102a63ae87770e3e1afa053c14502861d6a049c17b1109008e68487b1147d001e114818a800b001c1c785950b26030c053838f0b2230242328e1f14ee164c2ca827f000e23b4742800b0ec6016c2568d0b1d5e14941548181147e1e3464887b10f4a37d45358c7d088e0b34642863d1222318c3288cdf18d610dc6388c930d5a2adc4ea8e71136603241c78a77014e12b44ea805b000e16542c9876300160aa43c68591147e14943e8834115a62adc53c87a514d619f40be827f11da1554002811100060be456880f7194209641288bff08aa200c6184005871e29dc05384ad0b261d8c00582a90b2a14944ea89b3101e27c402d80070f1a164451f87d106822b4c55b8e7114f21874685827f190a302423281810f4a0b3432884371926111c5358911192231f46318c6b18e21ab433e817d0952129429588ed0aaa0c4428d851f0a420e8c28e890f05de0c4c0028a77190a29ac1428a03127e0aac15785b900460b6c131809313163042049ca7907ba2ffc0a9845518621f6404f8259026e2b7a002cda710a632dc61d80930546304453c800513160f745ff815308aa30c43ec809f04b2047426b811e8127016c53b8c8514d624441668c09192231f46318c6b18e2119432884371926369c65b852513e20d0466f8eaf1c3e23b42aa8e850d620d141ba82af06d2377c5f985b900461bd4117890b047e08e432c80a90126071c5a984e91b3a344431f40c99b2625046cd83110d3a1b6428f851d05de14d43a780b90192364c535891118fa37d46488e1f0b22302429585ad0b462fcc60f8b53188e179c36e8e011c2e) (ReplayFast.packedGroup 6 0x291462682cd0ca229ac4888c091922318c635861f1926333c22389d51b4e3b747578df51d0a001466481ad02ae1ab400e84d31c021d3c70b8b03073a205426089eb039a0e3460f822702ce09c473882c280bf00340018a6b14fa15f453b87630aca014453a805f189a275401e806d02fa1272036ca6b152a028c1158429092201cc30086b100da1d5c03d84a914ae0ab40a987dd01e60f7404a80cb15e501ee24880a3015a08ac535806d1712295a039c03b085203145e187ab15ce1c1466e405f814608ac53e849114920a2c4fe866d0a7a01b4045808f04de09a2028ca6b008315f42898b988007000c34089d50d9d00e62cc8530805b0f0c5c6825a800700b4535800d18fa244400184df1bea18746d38d0b19be18f4522862d0e6a364c25087450aca30240868651086e324c5c18c3b0e9e1d8c55b8e711dba3abc6648cd318e2366c6d78c870da6380470b83891c3e2c0c55889df1cf2130452084bd172621d46318c910d1a1df433e402d90ce000c0068a6b1a1631f452285651812043432884371926122453b836d09be244431e8cdf1b4e3b747578df51992334c63886ad196e2adc7388c4d192218746318c3b10ea1d3c5c98d9d039a36bc36e8e011c2e0e2470f8b031562277c73c84c1148200e402080bb0d9a2394150802c80732fcc5f58ae3044e1c6a016ca530e35000e6fa8ddf1b4e000c30e8d9319be18f463e8a450c5a1cd468584a10e8a134c2b28c09021a194421b8c9317061bd47008753156e39c470f80b914d624440068edd1d5e31346488c6318d631c46cd8daf190e37a403d8204800731f45358911001a3abc70f8ab7005a2adc7388a791c3e275453580391a1631f452285651812043432884371926122453b8ddf14ea24440068a7d0c7a337c6d38edd1d5e37d405d804104fa18040228c4d199212a46488cd318c631c443a86ad003a2e4c2698e01039a1d4c6f48797017237f45818ab113be39e42608e1303b6000c0be8248805b2fcc7388d0b148a1594604810d0ca210dc64984891bbe29d431e8cdf1dba37d46268c9118c631ac63886ad003a134c700875301723324016401f844e1844477801e807f37d470087530172377c5ce8a74805b318c7388da71bea21d45c981cd1bd21e5c6fe807b16062ac44ef861d1cf200b45f5403d93aa287423b81908007382470588df01ee29743b38bf500063042018c761022604f4319402d983e307411384c10c22317a00fcc5d03b100766d38cb702e9006e142803f05be0db412a85e50569005602b80530afa1f0c060400d806200b4496801f003a00345078b62801b006c0188a77002a1d8c0068a210042007c2c887e507ae24b400e8a3b16c6122c2488495141a28245038a79103601cc453817f0582274c32c81bf04ca2fa4184402d987e29aa00ec031002a1d8c0068a210042007c2c887e50079006e49687a5003e00c42c887e5002a28843b1800d125a008453b802d00be06fc0ae83710bd600f45b1844d03f628345aa881d14f20074069801a807b17ac04d8051014600f202fc3710e9607240e2844d16aa0072018c021125a005400f858f195e00b402c822b014609fc3b1838b16de1aa4535817d0bd629dc01e8b63091612542268a0d14f208441698031184900f6190874b05a60f4a010ca750059005649687a514d6035c43380210ec62754496800516ce025c00a83d70b22206c4de807302fe2ab43e8884f1012256200ac09713aa2b545b38015007a00843b1892d003e001411580a314ee327c2428099006200d451d80ed0b2609fc51f89d30eae1f4442789731012203442e81e300be083a076c01f125a275456a80050ec6008401e8b67014629dc1158031006a387c51d8c7d148a18b45f983850ca208f45358911030232443948c6b0c3e005404b8c9f090a02646c9873b0c3a302476d84df1d5e02843eb87cb184a09d410e85c70bba052c36d40a1909e25cc4b481e317c500d60ab8a4d015a2024406825904ea2f8c1e1827f00be1d5a018ca6b10f2072401880350d36063c13f80c5018e053c0bf824100022ab204cc80f033e213c3e88a3e812f03e44ea8ad516ce00843b1892d0026025c1eb80a1140e27d404c854913ed028604b801313aa2d9c49680210ec6001405087cb0fa221a42a485f28143213c404880d0b7a174c3554097803e004c3f2803d092227545b380210ec6001405181570146004c404880d17c62a542de82750d360f9a00ac92d141e0d7c5118a2b007a007c5358b430aaa21e4010876313aa06045b38ad501f2005450580130fca026453580a3152a1eb4179818f012e00c42634099903626f4453403d803e29d400a801301f2275456a8a0b125a283c5b1835f00421d8c0028ccf0d5608dc424884f045a084c67e8397088207e447884d08043219c5b389c113aa2b54637816f125a007c00280f701da29dc1b8881b137a00842428a071376006c069854307ae16443dd8603087a0262010c92d13aa26f44e080f716c6081c1eb80a100420dc407b876314d611ec686872d039200f40c68a5d116a095c2c385b50b660f2c415402186f20f5c4968073004223fc3fb416f94ea2d9c07689b914f103b653b8b67138203dc07640a194d621e407b820707ae0dc440783c9109e055c47f87d70fa20f340508c250b3214143d18225029e1dec4fe865b0fee)))) (q (q (ReplayFast.packedGroup 6 0x26842ac855511ea0da40498bfb0b7e16ec21583590baa13fc03285cf17ad00f6535891118fa29dc0018a7d095a387c5f9805104fe2eac2b080851b4e342c311862d070a194411e8d93094218743a2829f04fe29f425680490b2a2bd4604863d1bea31342068c910fb61ca466f843718d6324c6388b831b3630ec6d7803d190e0064581839d00be34142ba874d020d0146028853714fa29ac57a87630cea1aac3c0861d1a162fcc311862d18fa0e14328823d1b2612844888c910e5231ac30f8c930d0e08cc604800302f63b7470f8df513fe27540af86ed19be31c46cd869d0db200f40298d0b17e6188c63e83850ca229ac48887630cea32443948c6b0c3e324c6c98c710c5a08f425086871b361a7436c803d13aa057c00189ff0a6e187455f86ab0d522bd46048e8514ee29f42568e1f1bea107c12680731b4e29d46f08daf09be13846438a3b003227ac3658b030982171c1ce8391026e1dc425e8b8f0285014e73780b900fe1d8c2aa869111da2fec029407f94ea378426f86f51c02385c5818ab103ae13044f58c87188e36bc5a98da70b8e042c2ed4065838e066c1108065034d017e394861d1b4e364c7428edd14f239c45588cc91d2621d43c38b93097a29042608e79138a252474782c7120e2b8c11388ef1d45014653e8a6b0ec619d4355861d12222fcc63e8c91157e1aa468580031d0a29dc70f8df514f239c420f824d13aa01cc311862d070a194411e8d9309421ca4635861f19261a1c6d38b83187629f4256863d14ea378426f8b7b00be1bd43a78cdf1b36380405c8daf1c2e321c58189eb15621304749878702821e4c3c78051097901ce3b189ff133629f41d787810ec615543b288ed17f62f5c2aa876319ba1b1412b8a15176501b62e58cf107ce190c1f1405f99920d52029ca79143a1f3445d40518e52060a001c003082d00fe2c8812d063500666fa803e801b29dc1b984a506c5000e2b2800d14fa00642488a6b000632bc13f8a7706a62d242be87d716ea29e44ea870a807f1e5c01a8e00807b37d43a9874f1c02137c6ef8124806b1b4c0dd86dc803f03ec07e8697057d00662b28c7d148a30240868d0b0912194421b8c930c7a337c5358911001a3b747578df513aa31346488c6318d631c4356801914ea378426f84d30e9e007c6c98b071b3604947388e011c2e0e2470f80b6803f29dc535801914ea003453e876300060164142836d16ae2dd4354823302fa30cc55b81f0803331f45228c09021a194421b8d0b192612245358911189a32446318c6b18e21ab4006876313aa000c56d8cdf1dba3abc6fa8555006a364c5838d9b008a29e4738869d187600f45f98e1f0046007c00c890d15c633043a78b531d0a02e40a68c470ee238043cb87a8803f00d44ea8b071ce200340018a6b007a387c56d8c7d148a30240868651086e342c6498489122231346488c6318d631c43568d931b361a7461d8df51d5e3b7453c8bf31d0a007c26f874f017218f466f803f044e014201fc00d14d6244463e8c09021a318c6358c71148a194421b8c931b26366c34e863d19be3b747578df516a605346238e010f2e2c0c40a84c1148233241c3402391da008c5fd401f9b26366c6048cdf1bea377c0928e01007e1d4c62380b916a6307c00f8c1c807b000c56d8c7d148a30240868651086e342c649848914d624446268c9118c631ac63886ad006a364c6cd869d187629dc02c80bb15a2387c53589d5160e29e40068a77000602ec6c98d9b0d3a39c4685863d19be244476e8eaf1bea3a1401e84df06c21d3c15d80b9165a01464778771187a3a9c7498ab11606385c700814d030500f66c98d9b14d624446ef8125007e069201aca77189a342c55b8c7d148a30240868651086e324c2448a6b122232446318c6b18e21ab40068a7d000600d46ef84d31c3e39c453c893f15b618f466f8edd1d5e37d401e8c1f183a2b8c113861111de3a1462e874f01721dc461e8ea71d262ac45818e171c020fb40e7403d9ce229e45f98a6b192230244888c7d16a636746488c091d0a29ac5f9891118fa377c1f6803f015d00d653c8429050a0db423d805304aa190435940038006105a00ec98501d1000e4338565007a2adc73889d514ee1d8c0068a7d00da137c30e8d9318fa29143168d0b0006369c76e8eaf1bea302402f810d1d0a194411e84a10e8a387c00e800513aa003453e80030922333c427885d10ae29ac54a87ad014602b452680450ec615541798073006a096452c89b302b61a340be892f14e228fc147888d175100766f084d30e9e02e400e868d0ffa24bc238401d9bc231f4522810d0ca218746c98a6b1222342c6d38df5192201446318d9b18d636bc30f8c87192627ac6f4801d098237f470081b5102901ee051866680e7028c11585430d3609fc5d6406d8aca003401e8a6b1d0a377c6d3861d1a16364c63e8a450c5a30240868651047a12843a284d3156e39c44888edd1d5e31346488c6318d6187c6498b830dea01446cd8daf190e387c01f405f814608ac5358491040e284407180df02a607140c9818902fa0f6a028cc7d1922318c0d6403d801a29f402f8a7700a2017c0068a7d000629dc3b1856514d62a5462682f7007a01b40be807e80db29ac2be806d00e6292429e89fc80a3378470f80030922159452684df014601445f98d0b18fa) (q (ReplayFast.packedGroup 6 0x28e41978cee812b119463e82c5021a366c08f8094812f366c6888de8812b344408e4091867e0ef202ac8e310b6216450d80ab00a9023e53e81e914ea12b41d7811a8117190453c407f99be18f438c40738ec60d2c00580a680db164c541406b8d2e1a5419d87810eee146416a82d910362a8c3e78a070c0610f447d885080bf0a4c14c813880ab238c42d885d0faa212419785230ac600b2026c7df14f900e627c823880430b0402a401b8c86250a00cc77f05c1005e33f84f28013364c6d3861d03a9000e0048003002e29dc05d8a470041005e02680170012000c53b80bb06b5005e00d80090006006402680390cee29d453b8017017d00e600c804d14ee002400180430c35006600d80190072002453e8003107d00e63bf876113aa261429880390fa203c468d8af0803300240268047009a342c6c9863d19be017c63d8a450c5a1cd42508c09021a194421b8c930d0e3a1400d876114fa00240018df50f4219dc4768da70c3a2e0c61d8a771c3e2de40328ddf0dea38043a98cc90062334c6388d9b1a2200646f48b031bfa0e743b8806b1ce22ac47498681137e3a9c0b480ef0a6a0b92035c9c902c60e6407a40658176239474d8e9d11de2bbc1f883f3118e1c8c090823312c1017e0268009008e000c00d8a7d0cee23b41d7841f137e014e018876109f6044409785530e4630445ea86a117f901466cd8d10808729f44118ba48037006c53a8009000629dc1b8886a803729dc53e800300360e6c004401b80060024026801b0c3629dc53e8823081a0e9a00dc009009a000c4b180430036014c475805080a7006c3f880430e1101463f88a790f7a287448d89b90c8e22ec4ea89c310ba23844bc84d51126242417e8161015101360018a7d0889010e53b800314fa00242568043002e2e940f68afa8087000c53e83af095a2f4c00d800901761fc40018a6b02f6107c256824d13aa09f430d82e3080a039459c865d02aa053c3cf826b009a03ec07e859b0a221a5c16b8043007101363bf852501221f445788341078207d41e1401b803629da01ec10d18d6318c5b78c908037006c0018a7d001212b401e804796f229d201eca79000600241cd891b13721ee42568a6b11da1ef450e84db18f220dc44b8553080e0ffc30d402f8f0210f200dc003001229f4256800d875e2f4c535827d083e02ec256817b10d6186c171840501ca2ce432e814f182a0d3a004c7630012164429840098006002401e8a7518aa011c53b800300120a3401e8a7506da2d5c1c5803d1a162fcc311800d0ec629dc0018009051a29d41b68b570cea324464c81650ca229ac4888c7d0e5231ac30f8c93088e0d1406280c70cc209543f587b5094e12ac599876d18aa3b6c26f8de11812387c6fa863d146205cc7388cc9035a1ab4269874f017201345358003083a29d400d802f0fcd013602685e110ea307c60e8cdf0202040c10d86690de610ac06180ac809b29d426f8de11d0a2e4c6ce83ed1c02385c5818ab11d261e1c68889eb098239e44a48e8f120e24b42018ea3164e172c035402f890a327a004c02f0012011e0b98a78801300345a88565000629ac20f817b005e00f453a800d146200143b1892d083605cc5a5804d0b260ec447a8047000600f453a8a6b009a0ec447a8593001a28c44968b4b005e05cc20d841f02f600143b184090806014c001840314d601341d888f50b2609fc017800d1896327c50380050696106c19d892d02f628c402c8caf13aa00244cd810505e217a43cc8331048500264da80510e9a0b640048201106a20b2023c04717561014206805393aa014c3c08acf020a0b643e884f112e6133442784ff0b4e070c2c483c30dbe173a029c593193e281c0b980050696106c19d892d1896107c0bd8a310ec601444cd89b711ee06f43fb85cb087a213c3e882430122141c31481550de20f7c3078c2f04e600b2028c5930ec626d43a682d909e21e6410085a309f219644168a710e561fa421e404d801a00bc64f8a0702e60cec01e8a75000a1d8c00189290d522afc4d0899b009a000c3b1800d0d52266c4d08b7504662afc494802f193e281c518892d007a29d45a581730676312c53b841f02f60014204840315b2014453b800308061d8c00686a9133626845ba8233125228c4496803d14ea2d2c19d8c4b02f601642b6823101a20bc410488f506a225c442385e9168e1c541a48897042e2bb2028c43d109e06cc3eb8af900da09141938187013e0cd2026c047087a0f244278aed0f961f441918c590f8a05fc271822f1215011e20f8a77191e0a545c281ca805f00bc001876314f20034506891d002624a4518833b16ea269c05883250a9205fc29d84e50dfe1b12017c00d00260e2c01e8a7514d6000c53b824d001a003c0098a310ec6312c4968b7518b214c43548abf0f0209ac2a4817f1336011c01784e50dfe328a023ca77046624b4535817b083e11141d789d508f6011c496841f14620a743cf840502a22be402683df04a606cc3218c5b0b3e0f0a023c37f082a079c1b78367085610c42dd8bfb09fe2f5c2e781c717d21eb40cd8065044204c41df87a6807b0034073804707ea003600682f500a2164c01e4051801a043a01ec681137e05c2006ca77000629f4256876314d605ec01e860119623154146842300762ccc5e180c50d5229d40068363134a) (ReplayFast.packedGroup 6 0x98205fc44303bd02ee4df8b58816f221c341402f8eee00ba058cc4d17da0b741788697159d02be34b81d280fb3a6c74e858311de0fbc099807c815b27045b240a9989a29b2053c0bd00ad0296292865e812f095c1608891060901f609a8a8680d739e4035809700aa0e0c29b807c813f39e45818064812f019c29b40958b261492047c903013d021e043838480f739e403240799ce201e2032ce7100c901b6742807a80cb01944a486f900a601b41bb408791ba345a041c05306ed01e673c807880fb1dbc029407b914a014a03cce7100ca252437c8053070601b623e8e850f0901ae1c88e9480cf2ac43bc406595623a5202dc62d0e69015e316823c80ab3b7437d40539dba1c32027c93305d1011e1548a728087108453e4041814e29ca01ec04714e500c64948a728023004403d402d821a035200bc595002d00661bc8a72801b00340018a7d125a313c2bc888714ee2ca453a837110d62ab200ac00b11c5003653b8015001a006425680310006159c046833d05b229ac02b890313aa1f54027859b0a2213b442a4019802a000c5948019005a29e4248846d03da07ac57d802d14f200640018015001a2ca454680318006159c1fb801d93aa21da00cc003002a00343bf82a50ace023410a400d801a163c0018015011a003453b89d5003200c425680450ec628fc01e84ad008a000c0468a3f0ec600b453c8041082e12a413e89d508f6010c00e800b0d55010e1b88045147e02ec0168a7900062964552817d10fe01b40ef80a50b2e1d5c13a812901b6038c06f83a90326094c1868b38807b00f447685550ec6000c3ea89d5045602ec43f806d0d560294005875709de212409588a1024e201c353403d85b22a941c0800b003b000c0468a3f0faa27541a588e31092203400e81488063003453b80191a1600b453c857d00061f544ea80151652302408a8d93006229f40018a7703d229d43b28555049a01e43b189d50faa238c42489010796023a018cb7900f23abc6ef834b11c6212442e885f165a33040188003011a275434089bf09fa26bc4988525147e007403640319b4e1874232862d18fa0434328823d09421d1476e86271c3e39c47428094803b157c37e4019805a29e453589bf14ee115c00180151652003405d803314ee010c21f400d802a29dc00684ad0031003600e800d002a00660228018801b00540018b29005a003453c401d803a00f44df80150d0200b453c8b5b082e107c4df88ed00a5007600a803d14d600743d08416803b29ac4df8761002a000c51c8a770176275422b841717ce2134476843f080a104c018860509f6007432b403d8c7a337c60484650006005470f8a77005a39c453c8375082224fc6d3861d0e8a00f45358c7d122210a40868cc91a1619445288cd3192631c465b8c3b00aa2e4c6ce81cd006a2ca404689d51dba016c2568eaf1732019415182a1165a3a1431f8ddf08f6022c4fe826b01062a94434866302a624f202dca7706ea213202ac87518c63134648403d94ee0e6c20b401f94720512006ca7700190076064805b00a9006600180050696347200ac02d14ee006453c8a75003a0cf45358015005a29dc00c8a7914ea007419e8a6b00ae01ac6c9824d1d5e31f452289111a160dc46f08e1f1ce2000c66f848f0fe2019c3bf856b092e0a9400f8edd0a5624b401e40678c7a02a464881dd1d0a1944053843718d6324c6388687024a366c26980671bd2311c5358911030501ae53c808910ca2b9a033ca751662244c577403d95461ba4298401d803229dc53a802d14f202ec5a2883f003a05ac019401d805a29e453b8a750032007405d89f31a163024232862d127e364c41f8eaf168a11ec1b88de11c3e337c31e87350942105c5358c7d01522444328843719261a1c2698763189a32446318c6b18e204946cd806702fa244431e8cdf1bc229d401e8de90349019e5358a7514b21c744e080db01be038c181818904a6303a01ece85000628e402c802d1ce229e416582bb01922cb457780971661007605d8a750246021c3ab806713dd006653a8a77005a29e400189d50faa0074457850315e2006442f803d14ee29ac0168a7900b629d423d83710bda177c1158b2d05fe19a44dd401d9d0a275430e8da714ee29d46f0802d14f2000c60480bb08ca18b400e822b00fa00f45358c7d122202b42be8d931a1626747578ad5021a00145bc865111c608f4159885f09422cb43a284d304921a346488c6318d6187c6498009035a366c6888de900d6025e76e892d10f20e5423082bc80d7387c7388a791662150c477403d93aa1a045a881e90d9d0076604846514ee3a144ea861d1b4e378453a8e1f005a39c453c8003015e24440568d93000a2de447184ad189a217c42e80991d5e2b5400e8d0b088e2cb41248c7d059a1d14660874d007a1944269806b0c3e01fc6388edd0012025a057c9d514ee29d41b88a6b0d021b3c43540199206143451c8018812f025c59840ad94f229d423d842910ca09540458198805b00b455b40ab93ae1a344d840a998fa0b34086877d01ba3022053cc630e25028e34b844280a3364c028409f91c21f2204dc8cf04ed011e3c486aa805b29dc001802d095a1402016c963008e000c01688c90aa62de4476857e805b000c0238005013626e44ea8bf717ce1934016409b800625441cd8a768133))) (q (q (ReplayFast.packedGroup 6 0x275404c87d5109d021653c89b9143a23b43de8b1902c6304c45d8aed09ea087c042403794d61e9407f868112721bba010ca73004200dc24f402194de00dc0108a7314da001400187d5017a003c009851913aa0d2c60140bd94da29bc5398037004201ee0018a2f00061d8c00280130faa2d9c4ea892d014100565f1801480a724b4175403794ee29cc53780bd095a01b405e84ad1d5e342c53980210c3a369c6c98bf30c4629b464880870ca2015c25087451c3e00dc089812d098a24440778a751bc2134c26e8e85156e2754738849b18fa1ca4635861f1926002406980b90ee201541bb80530df23a9c5cb8b0301aa37a40d68050806f29bc0108a7301be02f42568a6d006e01ec0798a6f14e602f42568a6d00e6037c01080f081e729d400287d513aa223c42488e3093629ac2be84bb115a00444998ae7036226cc13582d9100a181a078c005008a2754046878d11c628fc2a083c280f729bc0108a7301be02f42568a6d1c3e369c30e8d0b1b262fcc3118c91010e194402b84a10e8a3abc66f843701de2bd46498a751bc23024269800901a6001455b89d511c639c424d885d10ae02e45358c7d0a5a171c488843916a6014425e8de90f22035c06a8cbb00f503be05e8a6d14de29cc256807301be03860228d1c81830d2c0058380817b02f453980df006e29bc0608ba50685030606f80210faa02f44f1850f14e6038401b8ba314ea29bc07383af174a0302072ca750756096c3248ba6818329d41d580e5074a21f43278485174d02f606f80e1006e2e8c1d780c1174a02f2060c0df004229bc5368a73000a038401b83af174629d42aa87630182195c242846881db1f5453a80e711da15543b189d50c5202344718849074a1e3451f80271112201c45086a6817b29bc53a88ed0aaa28e405e828081d318a468e40c18786165c4c988e2806f29cc53c80c114da037c5378a7914e600843ea89d512360014471885d006d039653a855511da2d3c1a1864f0e7206143d883bc81c3037c539802114de219c5d280e1000a29b4575809481c327543ea846d14761d8c1a588e310921a8c04c88ad14ea33ac3a18afd0e9a02844d940df94e629bc0018a6d01be12b4036c68d0ffa011403640df81be29bc539800314da1a2c2368ba5147602545d1800314da19543be819711a2000c53a8a6d0d1602544f1859714da1df432a868d132e07ca04ac763030202540d140df94de29cc0018a6d14f203063468574817b11a445988a90ce502163de8a1d0c6218d42a8825a80bf29ac27e80ff137e0fec1214021804229bc02f8a7301ce021439c8ae8810b000c054405f80be29e40108a77017a0ebc256829714e60a44536868d0efa348c04240bd94de008404e8a730e72039c00e409d989a29bc53680ac80cf000c536405f804229bc53b805f013a02f42ab8a371746019a05eca6f00be02ae04e80ab14de02b2055ca6d167e2dd2033c7bd143a23b42aa89b900ce030429f85710c620eac44f8b1909ea0e9204ec27f0109017e53780210f7a2874476855514e61d8c02f80e70476349c1d5889f01c61a541d24021804229da033c4f90dd61702010c02114de027462684ad14da29cc43680030ec61aa41c5806714d6093453c409d989a29d401080ab14de29b404e80ad800629ca055cba314f229bc0f78a72813b008414b8a75095a079c5378a6d14e621b43b1805908662e8c53c89b9087e1aa435589ff0212031c06289a105e207844238467157500860108a728137259c2e3403d94d6156a010ca6f00fe29bc010803d012f29b45cf87fc80ff000c536868d0ec60604498892f147e227202fc00314da26e4055403d94de008401e8a6f004229d453b86810d2a1a5c535844300ce29e403f857d0032017c02c822b002600e4657407f94de29d40108af500ce1a5c34a807f14f211ec3408a6b0d2e29bc53b876304fe0314063851918b22b9c16a80010cda053c2a28257015a0f6203fc031002500f63b186a9002500e63408a6b0d1a1a4c3348763018a031c3368ae70002091c16c854910e204fc5d640198d2e1a5422187630b2212fc16c84bf05aa29e423d833b003200f42a281e51032095c50389cf1512264445385c311fa025c403809a8063016422187630a322dd40188abf18b20b541198aa3140e268c40c89cf0071019e34b8695141a2952010c0a9006629bc0708a6f0042019c53a8ab70d1a016411586930cd21a5453b8a79000a0d2c2be876300fe09fc657407f94f232bc115805900be11ec06280c70cda036c57382470de611ac105811680db24bc399402194de31045378ab714f2019c2be859114ee1d8c02c822b01be031404e80210c89019e53780e119162adc4888cc91bc2364c5f98623014e29bc05e84370e761a3434082cd19a601fc34384d30c7a324463e87290ee6337c43a860d024a366c6048eaf1a162e4c6238de91c3e29d40698e7101aa0e2453c8de117e62c0c0328e7901ae0e1c571822711de019c02a806d06ed038e3b186a90b2a164c0a340df8b2200141a58a770ec60376349869501b6175435540db91ce2eb42a4824300020904359847911ea13fc2e040398232007c176803904b502ae48d80aa81af1e4450b40d589be2c4a069c4df0ea103464a284788197079c4a940c98cb209cc54b40c3863e0884114873c818323b449289270486) (ReplayFast.packedGroup 6 0x27400389d511c60264119858914da001451c834b008e107c1d78a390faa1d8c13985630e2a1efc32c8031057a1cdc4978a3f13fd011e1e182eb112a0a02021ccc9000e216c42b88590c3a364c537863d17e6188c66f805b010e19440b6873b023e1a1c6d38b83187629cc3b183c30b8e2da436a878b182e2e4c6f084bd1bd200ca01eca7314de0014003809d14e627545fb88e30c9a04241e14039813a001c5378021005e29cc01c85950b261d8c53c89b90aee0214652803d0e4218ac14d8a3f0b4e16a43e784f10fe500f653b87630786254c0658aed11ea16a412b87b3147e09b4318879f0742246201cca6d0ec629e44dc8b750eee1e04005834b194a00e41e188e313421aa201cc7630e4225fc590862b0536284c2a4843d160900be626809d14e60cdc0038a6f013a29cc01c8595005d00e6537809d14e61d8c021402f94da29f4519833b03a2074c4ea8a07159e002c01788e28067035458180d30712035c035403194da072453f4025804207b453787630aaa2f7c01280d10f850096537855511da1d8c5fd83b50c9221bc04780e4800f29bc003801f94e6039c04e80198e7234742928a4e800f00945378a73000e1a345b785950b260292003c02514e600cc0128a6d14e6001c0108a6f00e629dc53a801900b2007c0f681eb0062239c22f8763045607fc0fb811704fe1db433686930d2a091c2f586f301b500c65378a770ec616440d480dc803f000c058401994e600940198a73004a29bc536800314ee001c0108af500b202cc227845f14ea01cc3b1801900ea05f433e876d0d52152c1d680e30bd22ed42c9818b00c229e44a28001049e090c06c82671262194c3148a390e6e1c5439188f88033008453a802514e629bc536800314ee001c57a80b300323a144888de117e6188c64880870ca2015c6c98d0b094205b4649868709a6016425284a908c6387c31e8cdf1d5e026c53c8e71003e31f416287291b36049406980b9006229d4010800714e600945378a6d000629dc059845f0a162bd402c844f0ec609fc1a8866d0e5a01c452f82650f4e263c0988bac80632ed408c807d0ee201547538b97160603546f48bc90305007e53780730d0202d4034401994de08cc0108a6d14e6000c003802501661d8c0238c210fa62bd45998059003e01cc35585930a4a37845f986231922021c32880571b26342c250816d19261a1c2698a750a961a04162812501a6366c63e845f08c6387c31e8cdf1d5e006404d8e71017200c460f805d0b8e16942d18153119a1ebc04b8824806339c45368911181232446f08a751b262d4c6238de901aa2c0c0328e7901ae03aa00cca3914f226e435287b3164a1a64459895d0e21001e6268025000e29bc5398a6b0d0203fc00c827f009228fc57b820300790066048800780f229cc5378a6d000629dc3b18a750042016400381ed03d608ac4738b23000a2eac063834b013629e4521802900321aa42218038800f29cc0128a6f14da000c53b805917e6188c64880870ca2015c6c98d0b0942244453a80791c3e3abc6f0802119be05b431e8af51a2a302434384d31d0a026c53c8e7108f600c413f8bab0092004c3578081003e0a641498367010622e46648d9b024a21d40698b930172311c6f480d516062e5c3c280551d4e160c061821908de13a403b8006806329cc5378a6d00422bd453b80590ec61aac1198031031601c416581b8806329cc03c8a6f14da00141a5809b00621d8c01086ab046629e453b8a7506c610fc1b78063018e2b9c285847b15ce11bc1bd8a6d00b232544a280710372070421681c7044100c60128a6f0ec6008453a8a7908f62bd4536800314ee00a44968519088600c412180011502095c037409b804a2ada020ca6f15ea30245f980410daa020c63e8c1f0b4218ba00cca6f004a000c53a8019188501e6537802514e629b400180b280df018c063866d15ce01bc4ea8c6480d701ac03c409793820f7a041cbf30e521b5404d8c7c804b0094222808310da02460878a6a810729bc5398763004a008453b84ad10da1aac1198d0f14da020c02c80710bc5020e53b8a6d049a29bc53980ab14ee29e414b8096804b29f4537809d14e61d8c01286750b2616541e38c4f012100965378a73013a00945398a6f01450096535802480ab015437c8082812f28e43ea80a10faa28e4536843314ee12b443689db03ce0ee412380b703ce1da44e4819d012d02de535817b1372246c04b80c917d9028653a88ed0e721ef43cd89b919ea20e412187f517b1025e12f8b6a804329bc53980b70142008453e8003012d02de01080a114e60cda059ca6d016329f43b180b114fa28cc05b8717118102c651e893b1272146412182d9018102866268a7301420084537859514da0b7400140a1804229cc5378a6d000602c400280a114fa28bc49680b681431f5453e8a2f0ec624b44ea834b035e02844da402d97e600b46358c09007e1b8a058cc4d004229cc53780b3014702c405140b3804229cc5378a6d14d6000c012c2f5004a164c05940b194da29f40018059086628f405840a394da1d8c00180438d5229f451989ff0145009653e82f509fa29b4001851916ea00943ff80430886080c35a89bf1412281c0178828814729f434180290145023e088812f175d017e01f808e804f29ac27e876311da039c013805e817b)) (q (ReplayFast.packedGroup 6 0x440058009002229dc256800714da0054004801113da001a00aca7511320ee41dd800700120a1c64a40118006001c0088a75059e29cc3b180af0ed9004653e8003125a0332001c00314ea29bc53980670012001c539876314ee19d4007c28d04fe0d12001ca6f015a29bc0018a7d056e220c440843a800729cc007800314dd003e5378a6d001729dc0038009095a32c45b7400994de29cc0048a7d001e02bc4968a77000e2ca453a836d0ec61db409d86b0801329cc05480050022001c539800904fe0b3c2c985950a4a003c4ea89b3101e238a004c09116ea29cc3be8a6d001629dc008800706da003c3b186a90d2a1a5c68e8ab714f2095423d84290b8a022c1608009002a0a1404483b50d6500564ea88e280130024003401394ee0314300401194e600440738a74802329cc0078a7500221a5468e401193aa29cc0078a750e723312007ca7300fd0026408880b0b75001e5f986231b26008453780071b4e1874539809d001e044c09680091a1629dc26e802f08c612b46648eaf156e01b40538e7114da324400884a11c3e01cc0438d9b00a21d1408f8daf17061b7461d8e85000a03b406980b90ee201547538b97160603546f48de101d100466648a6d17e6188c648808719a629cc00784c51222342c1628355021e01042d4862e801329bc539801500da0084537800714e60274004802f002a2adc53c8a7703d607b4536801114e629bc00780150c52001c4ea809d0faa00bc3b18013067624b435580f916ce206c00584431092238c48088fb1012203460c81fd0b81004600c8a43000a22bc008401994e629bc0078629000e02743b18a7501da02340058a3f0d55005604e87d5001200bc007812d022629bc53980150032278c325804f0036013453a864910dd006e4f187d5025a044c325804f0d1629e43648b1d19b61fd200cca6d004229bc0038a73013a0024007802f002a07b41158019075e013400280ec803329b4262817b13aa1f540968113003210042ac804f00562d0200cc76314f226e43648cdb0ff215dc2ca89fe802b28bc029400f802a29cc007809d14ea278c34586a2802b003c5398a6f00da005400d8019001d006e00a8a6f14e61d8c0098675001d005604e8a7d14e6003c345833f13c9003e04e8a6f14e61d8c00a8a7511da1554073801b14de00545398a75004e003c53e809d14de00542ab8a79004200245398a7514ee208c2228a6d004a2eaa00dc08d008a00741d28023147e15040254015804200240078a7d159629cc00d8a6b002a29dc34089bf0176115c264401b800e18746d38bf30c4629b464880870ca2015c6c9800f1a1612843a28cc914a234545c18c3b19a602745398a6f122200547578ab713aa39c402f8c09000a0d2c4718e1f10ae171c36a83551b36014401a80d3017203c424d8de118fa37a41c68032802b29dc0048a6d14e6003c53e844500422b2c2708a6f000a29e441189d5000e02745378a730ec6238c1e18bab0341003e536801b002a29cc00d8013000e02745368a6f0ec6003c4ea8029000a1aa4471834b05b202fc1e1401594e6004c04e8a6f0ec6001c4ea86ab002a2d9a00dc9d514da001c04e8a7314de00143ea87631092238c48083c30a9e0f44229834b03562b1a00cca7300121a3434589dd088a2dec53c8d0f0b260972004c09d14de00245398a7501ce0062004c09d14e6001c537801b189a29b403980090faa28e44ea88d1050218a400580588013001c30e8da714de29cc0168021005e31340ee87451b262fcc3118a6d1922021c08f8b831876027400d80731c3e2bd460484631d5e337c01887770f02002c01c803d1ce2010c48887d513aa0384427849b1bc2215c63e82c50012171c02880d3007e37a401b404394d603fc34089bf09361e9437787cf041a080c5768af7078620c447989cf1452128a01bc0b9006712f406a80d7013d00c60038a6f14e63134536809d008d00b600d8a7314de00b43458094805b001c00d8eaf14e600bc5378bf30c4602745368c91010e047c0198a6b18f607bc01384c50d0226fc3948a791ce2387c6f08b5b08f600244cf8037008604bc439802d0016342c63880510061010e53c847b16b611bc27e83c30366209c47a8317061500de539803714dd00ce5378a6d000e006c04e8a730092002c1a580330faa28e44ea82810c520162019ca73003629bc5368007013a3abc5f986230c7a3244043811f1b26337c02d865102da1cec343803d00860124005834b0efe302473889110c3a369c5c18c3b1c3e28e44ea88e310ae16241e185c70ac61b543df81591a3a366c0288de1006a37a401984bd007e126c63e405991c621242b488ab048614943818606809329b4023c0050179010e0178a6d000e29bc00d807b14e500fe6858b52807b006c55b403990b62734471401b805e1114626801a8063332404e8a39000e1f5430e8d9314de18f45f9862319be016c043865102da1cec08f86871b4e2e0c61d8a730ec604bc01f887316d2171c60487770f021e2c0218b930792213c25e88fb13a237ac60b8de10065006e0188a6b09fa29b401c803d14e629bc002802f075e11ec04e8a39000e275414484c5017a238c0aa83c304661624139854f0ac61c5432c8047080a0ffc1ef83d904a6104c00d404794de29cc3b181e7179900c65368039007a29cc5378005005e) (ReplayFast.packedGroup 3 0xe53b8392800329bc0018a73000229b459d400394e60004536877c800300040068a728003000453a801e80030004003800914ee003a000ca730ec6000400180af0d5100060008a6d0ec6162a000c0010012001c53b828d095a002c53c83af002229d43b1800302f6120c12b80cf146e279a000c009000e29dc14684ad001629e41d78005002229d40018a6b146e005c1fc8001019e1cfc217400b80120054001801114ea002c4ea8a1d000a29dc2568007051a1f5401d884900261564049835904ae228c5c04015802229d450e85550ec629ac2eb401180123154003400b94e6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1341, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1014, ReplayFast.get4 done.1 1] = [0x4000000000000000000000000000000040000000000000000000000000, 0x40008800400a400008400002000000000000040408400000410000080000000, 0x8000000a800000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000808000000000000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000000000000000000000000000000040000000000000000000000000, 0x40008800400a400008400002000000000000040408400000410000080000000, 0x8000000a800000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000808000000000000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hg 1341
  · exact hg 0
  · exact hg 1014
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000000000000000000000040000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000000000000000000000040000000000000000000000000 (by simp)
  refine peel_all [102, 230] 0x4000000000000000000000000000000040000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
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
    exact (j11.mp hpred)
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
    exact (j14.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400a400008400002000000000000040408400000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800400a400008400002000000000000040408400000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 82, 87, 94, 102, 157, 178, 183, 202, 205, 207, 218, 231, 235, 250] 0x40008800400a400008400002000000000000040408400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a800000000000000000000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000000a800000000000000000000000000000000000000000000000000 (by simp)
  refine peel_all [203, 205, 207, 235] 0x8000000a800000000000000000000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000000000000000000000808000000000000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000000000000000000000808000000000000080000000 (by simp)
  refine peel_all [31, 87, 95, 218] 0x4000000000000000000000000000000808000000000000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 47 ≠ false
    have hv : Q7.OrbitH7.ext p d 47 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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

private theorem collectiveNode4 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])

private theorem collectiveNode5 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode4 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode5 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
