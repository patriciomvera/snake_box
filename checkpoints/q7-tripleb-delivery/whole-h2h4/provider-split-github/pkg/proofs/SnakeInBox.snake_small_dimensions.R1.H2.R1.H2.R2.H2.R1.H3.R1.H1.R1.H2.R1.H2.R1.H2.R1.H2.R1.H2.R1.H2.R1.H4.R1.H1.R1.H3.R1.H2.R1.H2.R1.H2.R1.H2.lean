import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x10d1e3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba1542681d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1111a7) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x104177) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2b45588d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x103133) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1887092ac)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346584d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6704e)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e1a1) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18bf102ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1101ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10d1fb)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1558fa)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10a177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15787e)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1181c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021f43a86d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x10716d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda19422825) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc778df)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x112a23)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d19b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x6b056)) (.fork (leaf 0x1822c457831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1101e9)) (.fork (leaf 0x114195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c6989b)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18ff1862e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1548f8)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c32829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c45788f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5a034)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043f879) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a133) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x118a2f)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x188f0a2ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e29c4782f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1101f7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11718d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x10716f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18c7112ae)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121ef)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11018f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21742d855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x184f022aa)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1181c5)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1131b1) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15229c52889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742d84d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1578fe)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10e1d9)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x105159) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc52895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10d1c7)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x72064)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1111e9)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5602c)) (.fork (leaf 0x1622bc568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1816fb2a8)) (leaf 0x1822e45a839)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1d439833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd660db81d4848338d41208e3686af22e45908a4e85df0bbc5d5435192da07221a6cba9069a30541b2434d86d22ea21a5c20f0b650206040866917550d265d081450a2e072a0d1c9a3034626a219cc1e70fb61bec3794333828a12aa18cc7db06172c94586430983ce1bec3a486f2860f09e46038272860b21ac4368bbc86072c9459483ba85fb26c417e4301882a0fec17fc395072e071a177c2ef13160bf64da81d485f72e942ca80910461041e0828107039d0be64a78953039108ee5d2823b17ee08da12ec25d05eb10545ce42ef9756261c0d6898a85db2e741748421038e0b4c19e42eb871a0e240e342e9973a1084173c07d01c50b965ce84210102038a16fc36f06ea073a16cd05d20d908a61148e9885a308a474b42cf84523a52166c2291d250b261148e908427084c6d242c78426368a162c2131b410b0e1098d9e8583084c6ce41498292365a15fc1491b290af60a48d92857705246c842b98292363a10cc2191af10ade10c8d76856b08646ba42b3843235ca158c2191ae10abe1168d18855b08b468b42a7845a345214cc22d1a250a4e10f8cf6844b08946734289844a3392113c22719b108be1138cd684373324117821b197509a61178cb684cf2e6c4664263973618e2130cb970c45020e5ca808284bb19a4127425b881a0fea129c6a116e22182127cb9d0076038a126c79f0e021db2119c6dd0dbe2ef2114ce8d00023a3a0e5c1cb1741088e51c8a3b039108865cf876f0eda24b419d803b173908763408bac843335b40f38d6e8293362c6c68147828e1c640a48ba4828f051c5d042179af62fc46be42159b4e36a40b9c17302fe2e7c3a28ba0842736640fa8d9a81df03bc6a1400b8016354c6a18215001608ac1168d530426342468c8d2b001635546998d3c842b34745f48d1e8427350c67f8bdf1a01002e1198217045a346c1158d0d045233f41128ced0446085410c821d0442084c005906b20d231f2005c00b1915084e1098c9884430884651421d843a32c210cc2191981085610a8cd08447088c66f4217845a08ac10f8225044e34bc6988d1f1a3234246858d0119f2339c66c824d0436085c65c8cbb196a32a407a8ca6849b332435a8cc4846734cc6a0422f845e32940ed8ca6845f085c654422d9a1e07bc688422b843e08a467d421f845608b410f821b042e332c6668cc5197232ec65a8ca901e2329a116c22719b508ae1128ce8845308a4113822319b908a61128cea844f334c0018cd4844b33840ef8ce28447085410f8cce842b086410a8cbe8433087410c8cae843b088410e8ca084430884111906920ce31ea111c00b191108861098c96843f085410d8cbc842b086410a8cac8433087410c8c9e843b087410f906720ca31e210fc00b190d08761098c948437085410b8caa842b086410a8c9c8433086410d906520c631da10dc00b190908661098c92842f085464d82170432418482f8c728433002c64042178426323a10ac215042e418c8308c74842f002c64142159922084e5cc8c8c80172e5463f4009801230cc0054211801230c4005420f801230bc005420d801230b400541fb801230940054007801230340054005800a2f3400341f5800a2f2c00341ef800a2f240034003800a2f1c003400180022f1400141e780022f0c00141df80022f0400141db80022efc00141d597362e5c5dc41cf97322e545db41c9972e2e6c5da41c7972a2e645d941c580162e4c00441c3971e002a0e0cb8b001506fe5a9800a837b2d3c00541bb95d6002a0dccae5001506de4748006836b238c00341ad91c2001a0d5c8dd000d068e46d8006833f235c003419d914e000a0ccc8a10005065e44f800283271ce400341918e6e001a0c7c735000d0636399800683171cbc00341898e56001a0c3c729000d0606376800282f31bac00141698d2a001a0aec693000d056e348800682b31a3c00341578d1a001a0aac68b000d054e344800682a31a14003414f8cb6000a0a6c64d000d052e32580068273191c00341338c8a001a093c643000d04963208006824718fc003411d8c7a001a08dc6150005042e30980028213184400140ff8c1e000a07dc60d000503d6305800281e3182400140df800e181c00240dd800e181400240db800e180c00240d9800e180400240d7800e17fc00240d5800e17f400240c9800617ec00040c7800617e400040c5800617dc00040b1800617d400040af800617cc00040ad800617c400040ab801217bc00540a9801217b400540a78012179c00540a58012179400540a38012178c00540a1887a002204fc30b00090276182800481370c04002409985fe001204bc2fd0009025617d800481270be4002408b85920002044c2c700010216162800080eb0574002407382b60012038c159000901be0ab800480db054c002406b82a20012034c14f0009019e053800480cb0294002406381460012030c0a10009017e04f800480bb0274002405b8136001202cc0710001015e037800080ab01b4000405380d20002028c0670009012e0318004807b0174002403980b20012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb0e16182c508c63ada162c4831d890b0e23f8ed2857b0af416184631d690b0e2418ec2857b11fc76842bb85760af42318eb2857b120c76042bb88fe3b3a114c2290576126c73e42bb800e3a2a159c2d10566126c73d42b3800e3a2214cc2cf0532126c73c4299800e3a1a144c2cd0512126c73b4289800e3a12134c269058a02dc6c182bc84d308546d7422f845e0b0c15d82b31b0108be10a8dac80a30a64028845d051208bc13484868abf1c2c5d1455d80762e721f1cf7f082e3df21bdc9b3135e0f8c17e42cb954e148c5d4412983ce112409781288003000416a844705950026004837a8aaf2d045a18333174909361268b9e8aab09c45fe82748aa72e8c40a8c39102505e60bc8b9e8347068c5d645518f2a2e822a6c79b1741152e4158ba48a9320a45d24547904a2e922a2c76f173d0eee1dd8baa8a830004454453f841e2d5a108c2110bb1039e0738b9c8a7b07bc34b453b93562eb229cc9a5175914de4d68bac8a6b26245d5453380020b2a298c98b175514be001865083f707ec515452d83ce04a21dcc3b917550f0e1e18baa888307ec22043c187822eaa295c1df00ed03860708b9c81d703ac5ce40e381c62e72072c0e5173903a60748b9c804f076c01341d183a22e82186c0050619057e0fa815e841b083429e41cd839a2e820d7c1af173d06a60d48b9e834b06945cf452983ce1bca11ac235174908de11b8ba4847308e45d245278ed62e7a28fc765173d14663b68b9e8a1b1d9c5cf450b84222e121b5c36b17510d861b08ba88a0b26a45d644f793462eb2279c80d174513c60ef865c89df00242f044678fda1ff458642b5973e1d0c55e876a854f2e7c3d28ac50ed5089e565841d149d02de15a80b71ac2358c6ac8d571a662e740868d431a8e34dc11380c39a3a030c68f40b7854e350c2338b9d1a6634dc1138d1d016e347a274c29d04f50f6e7a983db1ea9069e0d38b9e89c3106c4ff83fc89b7377c3d38de089b32a9c6308a9e890f121c66342a7854e352a239c47320611356239902e88cf0a9c6a6445d88ce33ca028c45d1a0500d601a8051067d13461888ba8899f402c291900c899b14742888bba86ef3c041bb8f02898338d441c8e36894f3d4c4db8f54894b285c5d6409b867a026c19f44a385d61044200449f97422214318879a893b00140e7449b9ce60a4c73844999c86391471a8e371c523024710449790462e9224aca8715162c32246cb9d01c62f840704341828a12ca17ac34517a20d02127c2f5173a0304127448985fe15ca219cba5047208c4259805d07e50f3606685c704f5074e0e98ba0870f2ea4188843100810d9e4d989af17790ab628d816709c50a863a4874f03910a4e150888f174908b614082708457082c10481c6843f10c421982198cfe1b2210bc3cd136e2eaa109c367175105260ed861681df1d643a981c881a73c041c38f028017085c2448213029208946c48219055a0a4c005821f045608b46b48d571ad6347469980ef1a3a355c67780d3173903be67b8d0b01de347c6ac86af1a0103be68c8d071a2e34b469e80ef1a9d0a4e1498d271a6634ea156cd33055a34f46a8800b1ad5122610a8db2842f371c6e284891b6a085c6db4489844a361415f82c7056f08546d84225856e12241538d51044a0ab469f44899ace0a9c6a58d431aca35645f68d56854f08946998d3a844f086c691422584360a4c694421b854e12242468225044e121c10d448d88ce33d2244c45d1a09121e5d48487198a18dc6614487974233140278cc2800f39fc0038e8089073aec0028ebc88ff2ea476483291d9511de7c683a31f1d11d623a9001159e400a23acb9f200214248014473a05a1074815446fa09a084482742afa0aa002482b42ad852634b4157845d04563422149c2ad08de119c149446f88ba341a233ccef174633c40408b9c88c72ea475782f71d5908c61188ba488c32e8c591845f8e0e203222eccff043a3402227c813174511365168ab7154910fe7f084c31fc510f65298c5f14a910ee4c28baa8873202c5d1443797420f7c0c38794886b2a846278aa880832ea416f81cf00820d32216cb9f02e213d40d44427945e28c40e444238ed22e7a20ecb331745103e066843107f9101e27384f117750fce25d84bd039d0fc605c80bd038d0fbe5d588b913fe256459083e487d32eac4c58c5f1319054636681510d910f9e16f833e87cb261c5d54359975a26b41ac89a287c71eac5de43e1956a23bc55043df8f262e82125ce35049638da1a8c96f06a10f763cc8c370f2d0f6e4e389c103a90f664778a3915410f464d38bac86cb0d945d443c99bca37ea1dfc9ad187a269a014c029173906064c78baa82f306040bc43bda02a083480b43b7980609c21acc15306b10de614d837887670754459898e87632c3c62c8b14875f0ff460f83f8875b3c9479d43ab9f3607ec7ce43a5a06e0e921d3c82d17490e061c09040874b0e0481f435f86be2eaa1d1ca1b17590e863678c370da10e7e3a68b6d154d0d7e1df8c13078105660ac835e87372a946388aa287271e843d28bbc870b3f8425f8fe2870340ec107903c86ff25a4111436d92d20db21bdcb651721053e0a781c886f30804137417982f21d9a1b6c967039105760ae81d486d32e7c3b38c4b0ec90d8e59b8b3d17790d7e0d681d486b72eb44d58c6b1349)) (q (ReplayFast.packedGroup 6 0x1b6436b8bbc86fb0df40e746b18b2a15ca048c09100ed1abe5cf879f0e02093461a854480f3023403c46ad89ca2eea321c29b0c851aae3cf81d48d530c7418b867083d3377c0f48de08d4b136c6e582ba8d2f13fc34b434b829a16041a546978b06084210dcd330435195601d80e285b30a0432a8ba280a30b6401d80508d2b3c2c349cee11de91a466ef87b91bc11a3e7f08a691fc500f6073803d01c507866ef81e11bc107ee1bd81fb1779192e111864a877f0efc5d6468d8b3a165432b44af895e3054259468b973e1c043dc85188d1326d433a85048d0f3f0c7ea468595ea2bcc55046358c6a149a341ce0b1c2519f615182728cb30a8432c4169947219f20abc16902ae14c20c4c5490312125a340cabd154119f645685408cef0a1c1408b9f157a0932339c3270642071a338c1fd03fe071a336c28102c609ca335cddf0f5237820a6c4b90299054e29b815309ed19a645c8a588ccb38d44208e368cc328b455a870506ad1976142827f1775196e08380e48cb31bd42944657962231c458746499062192232ac707173d194e04080e28ca32e8c1438281089e1c045cf464f9ab2355c0898119039d193629481c8831b0634227464b83921bdc2944649906e2ef2323cf4b1ec101e603c852a8c8b3a6c1718e9c8c8705f4137416580920592099c133023a1b2a320c2fd0a0918fe20883fa8273143409c85188c7b2ac455d8bbc8c770a845504639856a18d66218422842f085c0e7414d896e2eea093c127029a1b2a317c83503a918ae1938321045514ee1ff8c1d07f506de0db853a82bb2eb433f8505034605743674513896e144c2594627906a19dc2a44625949e063452b462384de2fec13a4621974a1c54419854a8c371b4c61e86cc87672eac17782fd0cce0eca30bcbab11722cc41f246158cf613c2287c50f09c5184e3a1875b045a2e7a308c27f051e09d2307c4f302ae113a05fc0bb017e071a171c8bf05c62eaa306c2010bf9182e432873f10c118265ce8031023203920d7cb9f03522fbc0d7416d82da071a303c74b0e8e0722302c61d0291180e2248447038d180619f8c11068517b65d588b90bd906d652a81b5149d17fe432874d10c117f606085f485572c8c5864295852a0aac5dd4165805602fc0b28026840b081c10281c6827f04fc29645fb88b611640e341dd83b207740e745f985c2140c19e45f78afa15ca2fac29b0502058c13d45f3964228b4586432f8d3213c2196c32d065e071a2f8ca35146e07222f7c7cf174517b65d589ff07c903ae5ce80eb17b603922f5c1cf07e604dc25845e9973a044c2f3c07f01cd17967df8fd0859b3ebc7c182cc8bc73d647b645899e5e3d222c3cf2f1e8516167838f1c800f001c778457f9dba3bc223fcedd1ded0b26164847e8ae338ec727456f9c7639522b6c2c11c4915ae7078e248937383c71542b9857237ea05cc0b91ba9120e6dd8dd488c702e46e742bb9b76373a144c2890b123dba144c2890b0e3d6a144c2890b0a3d12144c2890afe3cc2144c2890ae23c7a144c28909363c22144c00709063bca003c46305120aec0038ea288c7118c76f42898ad20a242b78e668ad3159c2b68e508acf158c2b58e3c8ac70b042b48e2685830b042b38e1085830ae42b18dfc857308541608de6842b02e415c8dd081730ac410a8dbc80ef077c05c807d03fe01da2f0c8930c55177e5a68a6e8b472d34462459796fa2d2a2c6cb7d15b111d65be8a6c88df2df446843d796fa18ea117c5a307ad021e2d180868437086c6a3822f08ea357a158c21b056211bc6a444738b1a11ca1dec3bd0b2d17762c685968bb73f747f845d99fbe3fba2ebcfdd1fdd17567db8fcc8ba73edc7e545c99ef20b422dfcf4f1ecd16d67a88f648b673d3c7b245b19e4a3cf22d7cefd1e2516b677f8f148b570b1477442299cb608a22d4ce5d0451169e7198e468b4b38c472345a19c663922005c00b1be5167e0058df08437167c10d8d248b3f348469c42afa08a0aba163d043055d0afe8229048856f410c82440b7816e3762134c0b71bad002e05b800b1bb908961348dbe816f167c15b82c7057e02dc1128d868b3f09a46e1459984d23702157d047055d0e0681c838088e740a42394597a04e11ca26ad02509a9164e81184d4877b3ffc1de458d9ffa0ef2243cffb090d11de7fc848688bb3fd422e42d19f160b42167cf89059d0eae7c383ab08ee3e521d5c3ab1f4516267ab85879e821616796857f9e3615c6782849b9dde120e2318eda858b3aac16242c39d520b0a15ecea5057911fe75082ba88c7001c23f84831d3e118c758448389063afa23fc47f1d9908a67378228856739b415942999cd20a62164ce650511001e2b782c9000e398c24d8e74800f001c741456f9c9a15b671c856b9c4615a670685679bf2158e6f182c19b9a0ae610a8db885633574117421588ea085416082b91afe356c1584215842a36aa23acd4508df348469a4051996a014216cccb300a10abe16c82af08de414a157c2af20b50b6616c847508de414223ac2af20b10ef61de901308ea40221dec3bd2039121e243901108ea401a243c3bd2035117622e900f08ea401222ec3bd20310b4616884771f310b461d58fa6859f0b3c23b8f96859f0eac7d242cd859a11dc7c942cd87563e82162c2c5059a118c75c42cd89063b1a162c47f1da9) (ReplayFast.packedGroup 6 0x2534331871085af0c841c482d688a72544229400995aa0022231c5d108c51d065a08ba50b3a1d52302c7410c090a1e140828705b21462414c281050e0b642864811888e0b5a0b4c8ef02d1184e3ab86128c1b171c306432f8faa198c19743418b2a0d02191c32310210e4622c8390904f2594388479d9fc23f8c21f879c8e6b1cd45d54697883e1a5a294c7d30df61d1c294482585c62e5c46040838102020a241c5990905179e2f38b9c8fdb1fb45d24497892e2e92411c7df0fb6208647d88f90391207e27f84f91775207659081b490332c94588481596822c42409c7d7161908ee5a0823a9023115c35b480f9eea0b3a18cca3b0631202e0bd88098092009a077c1c901de1c5c3e587f4900f17ec35b4805945a2c8458a480392a22c94400c7cf0d811ffe5d68951168214123f5c9510fd5034606881c68ffb10bc2e084028ff32e7406080e68feb1bfc29447f18d120d123f6c29d04751fae11184528fd308043584453964a1f3c3c5445188a2114c0e347b797461edc27946ed974621bc38387b70dd91d3e5cf87b90e121d3c21347e7886210123f1c0cf0a5518de213843487c70f8c2e94215842a1d941e481e11b910f4e1e98bad094e2eaa027c04f0c6e2e823eecf5d0fb31d8c7b883aa8d571e8c35547d1910221823e3c19103a90f4e7a983d31ea91f16010801f0c9e2e723e1c427116215022f1c5e305991efe2068baa8f7b12f409e84ae8f7705ac0b781c68f731c1c55b8a4e8f6f314c21c432986522ea208bc14d0222045c1f9424b974a387c2608e291c7d04365ce8d330219002644880088483092c1208bba813312ac04c84b28f6b2b4c56a83668f6725844b281c887230e443d7c2d3061e1ada18fc185001a0c7c01687a08f5b00b419e46ad89d61ab224cce450932387c714427784ee2f8c13742038402080c58547a1838e0fc4013479d898e2eea3cdce350e7638da1f3cb9f050206a20fbc4ed07cd07ce0f981f7177500d604d8035039d1e663b08fc68f2f1bac3cac143095d1e4e28b84aa8f23157c526478f8fca1e2e5a08b16810302045ce4783973e13d43c147878dd6000c0e74783806e069a1f3c31307cd1df65d2823917ba08d23bcc03b06d11dde46584b48daf07242f886d688c311845d147738e7e14623b8cb410ebe2e92230c7d708c1053e085819d029d1dbe208838f0a751c4634d86148a1f1c441018ba489cb038c03080e483f3139428741f19bbe37840f881f9039d01b60d3806d03511db616d83448e132e7c3838ab70a191726442860a809f013c5d442f78b9e171458642b185ee2ea2086c21b056204346a144cf85d618fa231c5c70be5089e457822685730cec60d834283a32e8409d81d903a101463818dc9173a0144699846317420f2437882b8844b1c0c6e58ba1173e36dc0f082251ba637a2239c4cf08e50f8e1f185c8859b1c241f182cc88bb133c22e43ab87c60eaa2ccc7030b310b2632282c8857b191415e45678e061bf42b38e548587191416145ab8c8a16aa134c70304d11dae381822481731bf438180b8816f1c0c05b40078dfa1c0c32280068adb1c0c37e856c8ac71c0c37e85628ed31bf438184628ad31c0c37e85688ecf1bf438185671c9d1d9638186fd0571085638186fd04290ac638186fd0561086e38186fd04350b0638186fd058238aa2eec4cf0bb90ef626783bc890f133c2434477899e11da2eac7090ba9174e38485d2859f0f8c16742d187c63dec16847638e123eca3b0c7091f691d7e0a1852c8ebb05dc0bd81c68eab051411c475184ee2fac13c47339756072439988ad07c91d260c18185038d1d163eb87cf174a0a6c2a38beb04ed1cf624c8e091c251cee422884103a91ce6344844117751cde442875710c11cd629a8c5b0a611cce4ae895f03911cc65ce8415005a038a397c02d0c0114de17b85368e5b0dd40198342810302045d1472b8ba22db42aa4729862e0c740e347278fca2d04585472582d608b2391cbab08220d7a061c0c3173915365d088850a991be62f886f903911c860be829b04ed1c7e14e80b304e91c7637e8703042a0f2415c84db1b951c6e5168b6b16291c66140817104f11a261b8837317750dae16f82f106d518663448bac829318b430c81488a8f1f3c3eb8ba504060a6c13c44978a8e314c24b47118fa22e8a387cabd0c751c364328ba28df32c842cfc8b1149d002e381859f0e1a372438586f900151c36134800a8e1707846da47099f5228f47d547039af6157c6be44cf899e2ea237ec05117391be611280b68cf31a6c33c84f08def02cc151866c8d8f02cc0b786c68deb05c4379c51509c5181634f86330c091bc626d8db68ddf145425546ed850e0b64279403f818218fa014c03f0052009a375ca6914ce0752374c17d02fe2a82373c1c901de1b7e34f8633029114962928517155104366ac810d1aad1b6620884048daf22bc52746d58d361a7c0e446d3973e1e8c31cc7430c71189e3138ba48d8f011c36241ad96d628b458b419f835a067c29b46c58056009a092c12502961b2a361c6fb0a1903d607a80f10d91048e36781230d9106de0d581b68d832d0432b46bf8a2e138a35ecb9f15961c1c1b442d785ae1ada35dcba100922e84290814502f6072a35ccb9f0e861aba325c1c901de1c4432546b785e614ca017c02f004d1ad62ba85728d67))) (q (q (ReplayFast.packedGroup 6 0x2e846e581e10f99069e5cf8281034d251e060822c928b14241cd47a98f5206ba0d3cb9f006e069a08ac115022d1b1e19386c69287395c15949419fc2132c7f1493f806e23da49ecde90fe124ee5518c6d153d24e62848a2d154d1db61b7876c8c7728b431d46798cc619e20f6c1ed0d1124de78588e8926b2c943ef8b0c8f9b0aec1e446798f9a19e2186c36f061913561e48e1488bb0f242b543a588ba13541d249339dc63bd2498c7d91dc224be7ae8ef51e8e249678588e91e6523ae59088ea92473f547998fc31e8e1f7248fcb21162d2476729829892370f2470a8e288617212c18544138622104a48cc0cf04f51a5634a88e8922f0d145e983428ad315a416449139fc223847f14027805a009a485c9ff11e227e2483c1c9065f19ec197458591722ad45988a4e800f001c2c28376920b15fc2c249038f961f340e448fd936a1cd247bc415067921665b5830a90272c94409445f97462cc422f48399c6a20e471b47f596da216221dc8b908751ede14982768ed32e8c59887070f6d1bc66e486f117411a567768ba91db20ddc34a47538ea61c5c3fa46f18ed21bc2479c28f04f523b641c81ce8de30f24378821491d722e41f248cb91620f922cec59d0b2a2c52464c1ef03a9230654b8a9d1619164e2c983a4821b15d42bc8bba8187030c08642159182030c10a42899192030c460828880a3030c46080508e3b2304061871c8b0b23242c24567818623042b345b1919216c21d6c8c9075902e606180b8800f030c46080068adb030c460856c8ac7030c46085628ed3030c3b44569818623042b44767818623043b34765818623043b2421b8186086a1e4c8c107910b0646080c30581002e460800b1c0a38721c0c8cb07010e9646583a491d3232479048e7918238023f8c8c11bfd18be4648f2288070fec5f384028827104c3f8452d906618ba09ac1350a59239614683b691c719c42fe48e1899607bc37548df956e1d3455048dd899612b246dc6ff0e05236646080c30ed20f2438587648adf15bc14c412f973e00dc09748d79646204a19dcc17067504be5cf812f034f140c0d348d5956e223a469cab5145a2a82468c8810f9217fa467c2df0c0104de30f81d4825704dc095852c919b140c19d48cba066201c81a48c99e2e232478b8bad12aa3c62464cbab071e3c62462ce2f09310e7e0a38807095d064e55e839e831b064c0c64839907209245d248c19bea143c6fb48bf974a3884716873c917b030420a83fa9177012c0e748b3882a227a455c5d10b8e2c52454c7991fb115762ae833c8f5b10843d64175884222a20b6c17502d915c62b882c883ef073c01981f6915300cc1a348a79c6a091471b45478182058c1408546914b25445d646438b96190a451cd591aae1b943718bbc914310c405a83fc913f10c405a8400913b171c01f47bf8ec2258c4a887bf0801226e061810c90df3854714886e913325345d6489787563be244ac8ef11ea0722449cab514ad1f4e3e987d503911816479860491230bf44c9899b0245223e5538c63154922362018beb0801222e215840b07f9104e2048412910f0a6471f8e52910715942ad827090f701c40e743c390f62c2a032c3bb00ca0f0a2eac14302510a662ea82988513175414442c98baa0b22159c5d5056516a62ea85a88453175411440078baa001a32dcb9d00da196a43ecbab164a0f9243dcc551629032e14d826e808b032c022802690f315ec10848758b8a190a439c83f036a064c0ea478b92c61e2a185c95906151fd651887f48d07390c24c84c10d05132e26484cb039d1c8639d8ba28c871c845f1864290e3377c3e08de08ccb19945d1486f9c8238242b5478789961e1a3e3c1390f8e14621bec97b12ee2932069cf011e06034c1be45458a8a30d428c485d9746198c3ef84f290b72dc442cc7d70b911e1e264878680d32e9414e823700d208c2035c06b096921563cf85268f2705143c94853802e004417f485182fe0de2427c1470c990b2e28a82ca909b2abc5698aaa90971f6c3ef81c890932ea4290804d06c1211e2908332908b1d8458545098a122adc5cf484397420a6c0be83488ddb0a045cf8b310dd91756730828d1cbd02de2ea80b70db6374a05bc0b71bd91b6e6ef8de11b9630046e4464d8be2193204fc6db0dc2075204bc67f0245024e04980970781027604f809d07810b9e5ce81c7017e0b9a420cb9f10ca1c22199c595066512365ce8421006e123241fca5118ba295241ec6990d3a072241dcbad09ee319429c483793e60ca41fd4835804a012c0e644518456114429648319b6e120c5cf8de91bd607846e482ba905b030414083b7876e09ca415c531082d1526149829b0a911d864b58bac8827104c5dd463b964219122d3cab70c7516862d385a11c6a38dc7168e211812387a381cb23149d1bf647d8aa08d872e8c591860e8c8b2c3462b8b148ba71a6434e822285a31b145cf81db004e072401d86c2859f0b4416742bd85a2174a14cc299057909a61348dec8bab02dc6f742cf8ec21752166c7611f910b161678f591ee50a2616686450dfa1c0c14442c3858619141628eea8ec70b0c77343ab85863b92167c3ab0ec503467bb82ce819f033c0684807975a2d1c2ce8ba48a47148c5d4428d900e0a345ce4807973e21bc5d140ef884e03ba3e1c015100d031e06387c28e23) (ReplayFast.packedGroup 6 0x1a441fc8004807f172c01f41178d120d9208ac117022a043c1f94a01820a179a4fdc09d012612c2389cbab082201f41dd46598e2619624a7c94d129d00e60e98039039527de208889e8e632adc5cf8036817f02fc39881c693e728b446f47938f2620c24f8c707164606d24f7cb7112c6205640a8c6f0e4d27b65918b0e93d32e8c3eb8ba30e0e219436149c58e0e2c8c52a49bf838e1d7402481d680030bcc00049bd96da1cda4d4c5fb05e2211a340c74d0d01117e22f8ba292fb2ad421a496d927a136c41847cd9b922e845cf8db509b61f32035c06b0955238e7aa8f5310d621b44de89c517791e562ca87948fb303044c246f98df2073a386cf5f0fb113ce040870d09e503ae5ce806d01d52356383870281d7041c07548bb974a220424b418d8c1e06340ea485d973a1084272430787e2188c105830690271d7440447938b322e846e58dd313511d2e70988bf1c5e1a0a183c281060d1d1e0b988d487f31e9c0f28ba080af015c02c83f880c31adc03089928583226c2cc8dd3127a3854160896d17451abe5cf873f0d5d158e20880b489332adc550424b973e2e840b38db70ed602dc0f08dcb1ba624f470c8ba31c12384c71784990566126c125894911c6086c006800f00561d1c6a142998ac60a623a3c1c7065a011237aca3d088a25f21c1c3830419106e20d8b9c8c830d445b58b0c8a0b23440b18b9e83e32eb450b850483d3377c6f081f1173e136c5d081e9137d17be0d7806d1175118628780cb0bde2e92067c0cf0ce2032a225c4f50de90e1e00c801b003a0e1a1b0c895018e07220b6c16d09ea138a1a4cbad03121902021c32516da0d845d18043147a204c4a88bac80872e8c2258b6d11a211841b08ba316da112c4ca8819100e1f5c2e4817d0a362e9414d81450f260d241798043009219c421946f987e60bc425a444b86c22e8c5b68bad12a2174c40943cd85460f321b0c5c308c2146c225817d09c613b204ac365012a0d82230cba316da11844ca87d70be511865d1886516621c1c42e84610e961d1c55b86f888c32e8c43284610cce1c1c2e28ab708aa28b440e843d055a1f1a4f1c6a111a1278650b812293bb2c3458a850f0e81276e179855693b30eb42d944e789ce21a61b982f482bb105417f80b48247048c0ae450b90d2142a22fc66308bd275e43287070a3127563338816858f199c16346e39ab21b8c6ab49d1964a0eca4e7c2f1039d273633f8ba4831f2e8c3808519031e154a4e5c7c714a92726565870706ad271e3688c410d9520563f28814938705f42e584e2937f07940e749bb80860d924dccab7135b28b4527450b9416142a4d5c4c709862eea40cc7d71031142e5ae8b1d0a15241e11e868888fb11f425a42f985f2241a4d4c6a50e1624f24d3c42f07f9269609981250a4d078e0f1815e9347013c02686c893432e942ca814504611d565d285950ea90ab627a82ac8d4b120c49e86a50fe1267e440821889ef0ac427b499d827612f425749999592142a4cac9511759126e7048e1309362e8a166cf470599264e01b841501c9263e78785b08cdb0304336498d881605322d4ce130495141633f8504857f0c842d442af857e0aba4a7cb730d4225e243fcba510fe1f24310456f966223f214cc56f129e0a624c5c2b3058525ae01b896a91fb199c47e40d19eba0342497c92f01a102d605a87e6931305c441648338ec63be2310cba50e2a20cc31043a7987e0e9a4c3c22b050209ea4bac7c90a5a154a24dc49b12d9257603681ce858f1f242968816856f0adc1634621874e30fc310495b9ab2027c6ab48ff84360aea476cf0f11cd100e1c5840d08051e1e1ca8397019e23b235bc037082a038a1e6c22b07990bee17f8404859b3d747ec87d905990aa61038ba505520bea183c7bb060d18be7f087871fc506b65a081ac8aa30e4417481c686f70dec31885508b530e5435b4451802e004c228431f8022003c18f42c38b520b0a114c229058516ae2d485aa870308a42d542bf87020afa15bc381056d16c631785b091d718bc79c48e78c5e3cda134c26911cd02de05b88e68567396415947f19bd61fc2373c8210dcd192e425864a90b723ac5d547cb8d42216a063c0b1018d1f0e00887c28e8b143c3a24679865223fa2dbc95b0cf10a2e2db828a8ea71f2c3a942d7888e0b5a0b4c95d02d1098e027826284cf0ac413342c992ea0b22274c20109d100166ac8d57000a193a4c2c38b082214ea3b3c7670591260e18884151166308c450486190fe1f2443049818462017411c496d92da21ba4bfcf3f1e8d159e1c5825a8533159c14c497d956a22e4527497b88220bac29d4979942e242a496c92d122a0e6a1f4c41708420fa24bbc29d0402188a4bace090ecd25ce31886ca918f0b7c1a145e18bc2231a1d0c67b0741089611287f0906320c43f848e99e1a23a24b8cb9d006e0a0407244e98f7613a2097cb9f050205ac09746a78d4e20824b6c94f1c7d25ae20a834692cb1034200475f838e19c43af496185be0d1a017c729005d140647d88f901dd0a2e280857908320a2c108495f806e140c20a8729068d25665b6881292af17442e38b0d1649253e2608e20800b001404f48ed8f7609c2122ce351c6e091447642499c6a38dc3cd8249048a12724a5c2cd1fb109f613e827a920b3b645d48eed06ee24124a4cdb7173e)) (q (ReplayFast.packedGroup 6 0x2c53b85a094f30ff410f8bac94ef382470b45a59c3e2e9400585a50b4213047058e1694eb110c43c4a7390422aaa533c951175904a60a0812892bb0a0435b45458a8a2e7a450c325114123a620a831b07f91f8e2e387d88ab315642b083fa845f08bc090408d956a1c0a03dc07b011a0e340ff87e289df166c277471190961c4221dcb3108750ec64a88b41076121665cf82db09ea25723f2c03b006e14323cdc08100fa21f45d147678ae21d9c332879a8a6718cc442861a88fb11f4299476984462162264cba30cce1da20f0cfe11fc6299c2648ddf1bc200743f28913173e1ec40f08ba08317062c0c8843c84b7004c00682eb04b515ce2e184550ae515fe4748eed0afd02d620a80b494e30bcc4234919802a004c2e3891894df02dc44d859894db0c6c2e184e28bab19c42ea81c68c0f2e7c05880ad159618743034717851a219413a43398e2e0ce24f5c32913d61002390c0df0e4129a6171855c9033254440c4a658eae1ed45534a639dda2ea42d78376925f3b844974849882a0c444504759975210c442446df8eb223ec36f4a5f82e20eda52ecba11b92136c20b437f883a150c1bf86568a9f201c2a78b0a942b1d7406544919072229c4dd448b8916124447b411b81f6046c293496f883614ea278c96f09e11bc6378856a8c171f4c3054217942a085a43cc2f109762812283ce211c510a0e14185b90a0e21e22d6c5ad1dda3be252dc6730cbd291644d82ba914b051452244179ba624f20c0c8a50b3900d65ce80370842217401a40e38302105c071452b80fa14aa4c6c4450fd117be147829f1775106620c898c81cb039427285ee923f2eac4a681808de720845d481e70722071a373c3130de5110605888890dce285c48f43c7878e11024f9ce2d1c8525f6478897c86d31bec1b4433b956a0cea10cc88904311f9643887e493272db44f943f985760fe243bcba316462e7c55b8a2910ca264a431c86310ed295e171834294a703045ce433b8e62142419d405d974a051401c8755134201743514a518a1213d4447484997520bcc4244a45948a2e824f0c8810cfe2782526c67f142e068a0c4cba5110219fc0c44a4b97420504522c52103950cee19d8a4494930bac3d749bb97520b7c29089bb06d5084e16f82f10425291e1eb8262934f0dbc4d34a458a121cc419e4a4395a62ab44474a4197523bb406985ae947f295c6238a528533382414c479b914e001224ec8a7093a1e6a51bcb1b166e195a51ac039039d1bce27686f28d7f13b435f461592d21852519c41d0afa0c3a2fcc421006e17e21dccbab0b020f3c1dc487790ee094a09acba5028a10ca096c12d026928ae47888d2902720e440949a785b60d0a449c3f30996224a464c5cb0ba2234a2fbc38b0bed22ee4a88bac902713043cd8ba50006229c0e747e785d610343f34137973e04dc31a47b792a21dbc5d5449791761edc24b40bd817a00b440946cf8cfe285c44086a10d9d1f9634888c903d11f463f287d090af0c444d3430b91f223ec18541738e9a1d0c0b980cb174116a65d18e090b5108461428210903705bc416426b945a09aa31acb9f0e861aac31a481587b6000c10b46a390f604ec0e74553973e1c1c55b8a290542272a294c4f506261bca135cb23061d076629486fb1036154a0b6c5cb04d607645d2885f102a1a8c1ca851708aa0e5c0b64815902a2eb20b6c31b02d91a8e3508b9d065917ce18d89c284d709ac5d5895117590cb618d88bc84d707645d28bad0d4209ac2e5832d175109ae5a0826b16462e8a196c7d9173909ae42b885f145a2c4a0ecc85f03b208045d186a104d60764100885f10ae17cc4a88bac84d72eac1358a2d11ad09ae0ff81fd065a09ac35187610c7e2e720ecc5cb0d4617d45ce41b183b204c40d84543883a150c5894a298e0e2adc0da40e38a6a02040714a27973a039c074803b105128962ca84450f790dae1b581ce93d32adc143422d8f7608b24e6c75d06f1264e4f487070f8e27124bcc043055a2e7a364c2930536273436447e7819a1f9a48fc67f01e91c764a88a2d123d181e5cf86070a1919be5b682230d01197e1c5856289e3197c33784f08de3226c37842158e3a08545cf482b90560b8c19e49759756035406d82fd12a214d23b2c0dd01b6256a2aec3130ab909a61348ddf016e1dac6db8db517fe378232cc807169109865ce803b04c10a6614c8ba282bb0c440ae40c5818a196205fc0bf17390b063b282c0902700444094075974a04f43be8075095d063e0c78b9e92db25d45d1478798461e1a49cc94d12f106b64b181ac89cf0c4c27348fd93262e72156c31305591ade35b8b9c8adf23f45d5454b8ade2eaa228c4f51271003e00784508a17148c56b430f962631ac5864001861e00021d3cba5074e152a193cad10a1505961938164857f116415f432f92a60cba10bc2171ea51a964b6879288071a9441840238b860c6c201401d803a00640f4401f8046007c0f446f58dea0d02511c03b01c50c8619083270ce20c8433987bb0ba9288655e87430735287e516897c943b28b446b4a1b81822e720cfc19f03a928560fa83da941f148c55346f18de21f3243dc1d3007221ea506c84b1619281e09c818c940b12d45fb84b09313172c4c447c18f82108a501c2e30775085e7aa83d3042d0fe66998b9d1a860f2438e8ddf1bc2) (q (ReplayFast.packedGroup 6 0x1f5c07c81930d022ea42918329121a244420a804513060134218889f109223541b2876104b22eb419b837501d6153c39387e6818b049c5b680b91db22af43a683d910ca1f5c699804b1b962e846a180c311b236d46ac8d570f8a00dc14081630dc2046407987d10d3a174c41e826d018a243400281b111a909b63a68b6d0cde1a643e840f38096372c134889b0f260e045d28e2101e6127416182b31c7e38a47048e12834f17f4161849b056505c64a485fd0586126c15941278096372c134889b0f2638641c08e4b0452250c704874a8187226c1fc405196da2872025c0c31a86086c2cc80b700962e9470f85a5034e05c402880c31a86086c2cc80b70096169405c8ed904da2e943e7873f10ca0ad40608415174a22243e785cb175a0cb44748621168219fc3b083a30c4e068c0ea86ab0c3e049c318852f0dc225c215ac2f7137a2af45b6833907b220f2136ce4b0452250c4388e091c2d069e4188683058616a415941718186012c5d28d430436166405b85a51c3e36d42018683058616a415940518186350c10d804b0b3202dc2d28e091c2e21c416189430566392c2d487cb1061012e5d4805101723b645b58a2d12fa069c5cf8281006e09b4210817109ea10b403680c10095069e0d3805101723b6451680c31a86086c46287cb01821bda136c1a700a202e476c8a2d0186350c10d80c104da105406080370502194c1f7426d973e23143e586f6834f014405c8ed9145a172c5b5897c81d7194c43e404b86262e7c27a897109ca012c42c896080a3030c6a1821b034e0c6c5d480c1082a166405b82b50b8e080429d85ab10a60e5c1c08051064e014406080c31a86086c0d3831b056a171c5d4898517562c941888bad082a156405c8ed9145a09b43a18b6d0f1e03ac1b443279c96285411487cd0669014606080c31a86086c0d3831b056a171c5d4898517562c942cc80b7040216ac1c084150a760e5c4298311175a156405c8ed9145a09b455e8037050218342ad87bb0ca62db43c783270e6a388407982c30a520acc532886f0dc6014218dc599016e1f3c3eb84911c9608a44a180f3080629742a38db4856b0dfc5d68a2d1752069c05c8ed904da0ad40618d430436166418d8bab071a0e243dd826b0ba22db4416437f8186350c10d80b91db228b45d481a704da0dfa1b4cabd10ca2db43fa86810d3224541b4889486ff196c5b688d6863702dc4ac880312ae392c248882d0452058c4a18a5d01e50ad606084150a762eb42e8826a84db2af43a18311018210543b0853b111a2eb42e585c70ba225a44a8896718d62a8426c8bab122a243447a889511aa212c1bf81e70df60c2440882e10e261dd40e382b502de1b141aa895e834f2ea451680c31a86086c2cc80b701723b6441883811c321c645cf828101821f5c0d38b9f050200dc060817109ea10b43c1806d0abe0c6a0d3c75716da1adc04083e1173e0c440608415025e069c136816f0a760bac18085ce834f2e7c2818281006e03040d381af00da157c18d43e1943e2ad41f0890d11ea236c41e81c90c2a2eb238cce4b0452250c704874a8ab70a0406087190ab61c943c347198b8e14ea2e7c76112b22eaa18dc0370622105447e84e500960b7c0e7896b05ba0b8c04640eb9c42166405b8db508060e042e7831b01d621da37bc65b0d7f0a0452f465b9c96166405b8db508060e0470c8229128638243a542f78ba61fd2061c0c3145903ae0be86be818703ac17b87190e7a196c37b8db50186100a32dca5d01d60bdc38c8a6f1c9602e476c865b118a02cc3b58db5050205c453d83b70452250c53b88708e7b29bc72583811c3208a44a18e090e951c6607587cb0cb5173e3e68e19117e21bc4c542f781723b64075865b118a2c8c17b896317590bde2e285cf01660bdc32288d70a1e2e947108e4b053a1c647048db50ed602dc53d8e17113608a471684030e7a250a32dcb2301d602e476c84150e862ea44c188490622227c46485d10ec223bc32d49e3928608a2462c74301f11f9e5d28389071a0bac3018671028610ca07ccabd01f1196e47a8a0c866b17f44a140f996d623c455040eb81d6226c41840eb81d6392c6db876b016e0e0470c8229128638243a540f39c3222fa075c0b91db2196c5cf8281016623f407980f9006e2ea43638311069a0cd41b780eb04da05ac3f3465b97562ea41888b9f050202cc47e80f301f2105401b834d066a0dbc32d826d1092253c5d64045805a05ec18e8044914f086c2cc45fd9c32385446245ab8b32100c52e85fd1b6902e605c876b016e226c20183811c3216ac704874a90e32e9470f84c113e52186082883980fe03b200ec839003a21c424e46a596e6278a332c2dd05e902e65d483111b6e226c2cc80b7001602e452e8e190b4216ac704874a8923002c2d08e091c2d0e060058e190b4106c628181b08173226c2cc80b700162a041c08b6d1b6e1d346da889b0b3202dc00586a50f2629f43068ba31c12219470b85a10b5621845d48665114e02e421884908173350c05c48619c8638b471088610ba629fa540ce190b4216ac704874a94ff21945b6874d10c20ce45d6869d06da1c9a53ec89b0b3202dc5d28e1f0b4a16ac53e84c1174529f67218e2d1c12385a05cc0051a6602e2341ce191c5a1a0a1c0c89b0b3202dc0058e4b070216847048e1694f7) (ReplayFast.packedGroup 6 0x1f5c2e740f1974a299c5a0834881c303841008ba9173a03cc5cf874d108203c455b88650e0e146409c8ba50d4a03044c28bab166204745d6832f084e0ce40c882fd17562cc4383832f084e0ce45d2886512da06ac0ec89550c4d0766213886506c207641df411d973e21943a68ab70e0e04e408e40f381c22e745d4816504c2081c079426184c22ea45ce83d7175603044c243d7975a2e942294263897e0d02130c0e104c208045d2426181c2143c5d681ac81e717ec538820481c303cc1308b9d01c218345d24261973e21943838ab70e9a04e408e40e181c22eb422941dd90ca1f54331880c8353139416f411d973e21943838ab70e9a135408e8840803f007c00241679a6629145ce845d0ecd047607885a504c1044e01b842105c217e460b88cc81c3038408e81670225062622a82ac82cf2eac5d4856701c218b45d68b9d0bea2ea40c48baa81c303cc5ce80e102ce2e7c4328ab70e0e1d3438484d501e2098431483d704c5059e5d582e1084200dc2fc88cd182e2ea2070c0e1175103fe28b845502cd03865d68bab0ace2e745d5842101fe142455b833b0e622e7c16d80e10bea2e92089c3ef173d03865cf86a116e62e742108505050206a40ee807f091a038408986ce81ff17dc5b9848301fe1bf4516448381e617dc5d58b2316e628b40c484830c1a2e72241cb9f10ca1c1c3a688df0f7228a428688f9104a1784130418987162e7418885630d420e442108ba50f921a945cf828102ca00dc1738b4103ce062424145f7809e11541568b9f10ca2adc38386a509aa210c5d245f594a617d2241c7b3049503ce5ce8483174a16540a285f7166228b430384450c2a2e940798ba88c2b2e7c3838339097e12bc5d446078bee22e45988a2d0f722e7c2418b9d0c1a2e92079c0f3088a16542908165091212041a045f789062e942ca8bab0bee28b4591860709062e943068b9c8c0f2e7c43287070f72181c45786148bef11142fb46158fa61852313cb9d0182253c29d841488a72db451684528c43198c4a9873489072e745d684828c2b2e7c43287070c1e17f2241c7c916da06b45168453175603044c28ba8831b20fc0da818c82cf059c241402f805e17ea2fecb9f0e9a2adc3838a291395175640f820c8afb11142be457f8afe3cca2e7cb6d04d516c632483a68ab738842ad43ab86220dd41d545678622171c529856689ab2e7c3bf87728533135414c457d871615f43f44315926e0c52278cbab12a213c22d5ca3f083a280a285c99d0df10a667108e290b560a620d6cb23035906e60dc850a8ad720cc2b545ad910e007404e431b9dc20c6a2adc4d50ab516a62d4822886370aec18d45ab9c1211722d4c01d110d169652386288b332eac170857d0775055e5d5815713a9141e5d18e090f9e384c28345919c6e1fbc5d1449f97421e8c24f456b91da0dda2adce290139153e30f86d28a5325341d9451b8b22162c5dd44f58a2a29d2278c9d117550ace77082b289832e7c43286ae897b15c400e82c888ff3b8c23f449d895a30ac2584097942e1a84440809689370b6413840b3816619f2248c95d1739120e27a8a6c88af0ddc5d440d381a62ea205dc0bb099d10ee0e782df075510b625e842c875710541d5442d827a12b218ec2e1063a1eb2196cdc906590c6e18d8eed1de9107e05e81c682070dbc3324047808e040a201c28d10ca09c21fcc18500510a0e5d48017002a19cc3ac426f819a0a8c137409d9c122e8c44382830982388422e4093813a024c25643ef8e9a21021f0c34f14090f2616f83ab806618021c0c61f0f810dfe19488f111190dae50889fd13f1085622e870b042907360f281cc86d3115c17986ee86cb14545024339959619a219bcbab166214d214bca17134508fe4eb8b9e816f02dc45f4237852e08fc0478236866b291422e421b843624f43f886db11fd0cb64538dd30fe229746db88fe864f1874213425984b202dc2d088bf13c50c6e78888e6862b3c44475430b9e2216c2160c7630b590aee3b18efa856b0eac2d642b387563bea14cce4105650a0e720891c84d309a470b426d84d23862005c269001502de05b8e1884b302dc0054215842a15aa10dc21b090507663f081d8849727845d6405d80ba2e82114c2c1053108961b58ba884171a8c5d041b18f7617520d3c017149105c621d8baa82db082c48c40b5862202d20b0c69b09e104a65268bac824f28045ce411998c60c2a080c9630f6d03e615186c8817b0c5405e40f382c204a2062c04f0526040436640c3883e0a0a026c0d70e41012e49589290a19011659283b2804728b40258dcb04d2008c725804d00460112026c5a50452250c4388e091c2d011602289891136196a011c04b11361e4c6e582691c320e0407c80450096013444d8793018a372c1348e19070238243a5898b164603cc5d5889b0f262e847048e1316da1f5c6e5811916da1f5c01188d1018605b46da41199c4238a471f801d07920aec6da860d061e2eb207cc8710b52262a011cbad0f16008c18740f39742010c5d440c58096372c13483810bfa126c4c5404d809601146e58269044a38641c0804d173e13d45d483131742146c2e589c308ae092a026c2c31c121d2a022c04b1b9609a444d8793070205c40258dcb04d2226c3c98381034e049c05c8ed900962e840628a2d054602cc3a68abd16da))))) (q (q (q (ReplayFast.packedGroup 6 0x4945d48521001e03042aa828504fe105418880f5080a06cc217842b029a127207ac445082a0c44202842f0856053425a858b0a361a242ea40a1934a14b204acb9f05422adc383828d105203d448184270789014e5d5812501e22ea4290800f01820e2c2088555051a0a0413f8b9f04de2e94102829b009221d41bc81450b2a21441eb89a10eaa27340bd898100a62adc04a8b2305b228b44f481390e8e08fc0da8a4f0f0206443e3873b05c610e438983c102b205542bb8a27106a02841ea822f023d09be5d680f103590826179847c824b08045d280f1175a06b2078cba9001e1f8c5d585c701820f2c1bc8ba5041215541408b9f051a2adc24d827704de2eb433f8293062210541fe83a3024a03c45d24327973e1ee4193874e8797171c0608ba902ee05ec17f853b082908265d4862b041203042e380bd060103c63e780f0824b0494099851e878b183c2a943bd82ee082413b4205974a0814100804914290eee5cf87071662117c5cf82a1156e063a1dcc8210b4d0c3618683c507962eea12bcbab05c2108412b4221903e1e9c11043b1975610841dd87af00fa1d72057c68b015d0e9e01d842287033d1c22b89248697176c1a5437d8a8a108c37d861d06d90d8e13182b686bf12ac2cd814c815f02bc0ea434185523d1c1f182970bae203c14a88a9055e3fac1a0434b852a3fac15b834188ee098a195c539034627041c7835e858b3d7416242f98bca3fa2163c7990bb10ab67a68f6285533d2c2df42979e963d8a005c00b0b410a5680f85dc8507407c1de4263a03e164a051c0a3069505c60b88baa81e303c45d6423f887a16aa11bc80711b902ee00980ba835b1f3c0d641dd914a2e82057c381173d02b605680af0881069e00881a683a3110c37341c78b7610920c3c32b07f105b611b8ba482c31f7c0b040bd801a02f20b2c5d1106d056e2b58ba881ff03fc2594157975628f43018a33071a1c4a048c38d012104760a284af09721484289837106ea0a5409a40e186c614fa02ec5210a15003e5d6800f01e6183402e8bad174a114a06ec3ad0b6902560a285950a422eac4d4807d012501760078bad01e6038402e86a1175a285c0078ba902ca2dcc07982810a0a02542e3811d04320a0c1e64095910201745d486a1175a19fc14b8b730a0a003c1408a170a422eac20881d1012a220402e8ba90d422eb433f829716e6141400782811756037407940e18c1a2e9204ac5a50d9e03841fa83ed07ee02542be40dd8546171c0b68a4b14b501760608bad01e62eac5d485c71309012622c8a70808719fc4e3400f975a03cc2e38a2d0086056c5b98bad00ba2534079800f0b2a01245988ba90a422e7c3a6884100762adc432870702721bf4188849901ba277c47c8a1b04021f4c0ee880b02ae07242fe81e7088a122c244415b945a2db4007805d16622ea42908043173e1d344208ab70e0e2eb4079849901f6061c5d680f3173e2adc43287070e9a04e45d4852100ba0124007898302b6254406e415b882a0c4408e8b31108200ec060815b07f9061e3e988b1149e2964222826282b714845cf8865175a0e8c0ad85fd088a18041a7833281bb2cc438386f50a961bac19c400f973e2e943528b9f10ca010c55b87070e9a04e402e8b31174a03740608ba9108200ec5d680f3055a25541cb8395058e17f40078b6916c22e7c4328ab70e0e1d3409c8b31174a03743e4823f01e617f42228881030e2e94440867f173e219409c84bf032206ec3e381b705fa06ac50982a907a1061e52c88b703aa14b40c383a6801f0c4424c832f10161d740e381e70282003c44a8493091e23da163cb9f01821d3442080f3145e28c420a898306220ff433f888105f20e8c07a42a9873e0aa2156c0c10a76105202ecbad01e62eac2e38049808610445d48b9f0e9a210401d82ad174a2db4163805d145a0c4424c88f1134e0a6c50d8048858f2eb407987d917510ab65d680f317522e7c06086a51309010e5d680430b8603ca021c043175a11540794043808625e45d4415b8cce19d440b815b138d010e02182ad1751010e5d680f300862eac591838b173e1c1c43284150a2e1f5c3a68341156e13cc09c860f0b321bac2d58a2c831f04e4307818f03a906263e3837c81ff201c27b8a0480872eb402185c301e5010e5d68ba5058e2ea407f83b1008505c64da86670a9605c44aa896e8087010c0c48b9e87632d0440c42c7974a2eb45d58ba907620b1c50b811d0b490ec619284111142197c4f740ff96e617345d28bad17520b1c5d58b31076217345b98ba9058e2eac0218b9f01fd0ec651683b0858f2eb43ec80f281bb037416342a9974a1f242d8425785be1a2403f83b8840b2e940a282a880bb1d5c5b98b9f156e08fc3c0877b111e24ec5178a3111f61a9c3054049975a03cc29083910092095c0bd81770aa101265d288a500ba012410245ab8b5629522d2c6a1133d13ee1888964870713ec1c1457d8c1217a40e7442589d6160c21282108acf13b42f945638f3a043c317450d90ce2ef226ac03b0e11131648382de8257116c09543ef862e0fba246c2e3122d120e17188c687df00dc28182d511ed0f5e2e3857c82bf1314121815e877f1f5c431404d9c6e013471a43498032006c06940e181c203cc5d642618112155a103cbab05fa18820ecc67506b504760708bad01e7) (ReplayFast.packedGroup 6 0x32c4a88b25027e2ea20a7c181061e277449a83190a1e190c4c08ba90a4221e402e887b0756050655e8895086904fe02480bd0a4206ca096c96912ce047644a870e80cb14840608b9f0536051406583b7015e01944df8671051a19cc3a187a7074e202207cc1a3026d02be0fe80ca80cb1aec4bd4011975a00f4024800f00ca0a6c0a2801116d6258c1e18807168202bc0fe812d04ee26041fa83ed137502be5d58ba9034e107a008c00f018200f4032829b028a01245cf8bab00be10445d68011015e2eac07c81a7175103e60328145100e2eb45a0800f007a0a6c5cf8bab00be03e40fe8771130209dc2de8ba9028a0c44257811d00ba11e40ba40f9883e2ea2057c3c3071e25a44b382a101f207f4096813f04ee09e42af85c10b7a0a3413f8ba90a42095c27d842b015e05341ae84af03ba075c2c7822081f32eac07c81a7175103e620f8ba88023003c060803d00ca2eac2e880cb002207f420f8ba880cb2eb40248ba51682005c5d68049174a2d043e78b9f1756017c20880c1007a2ea40d383110a42107c2b381e70282053c2e8854307862114032896912ce1efc1b689f7156e0a841d18aa111ea042408583ab01f208641f981cb06ba12c20a7cbad00921dbc4008b22802f2dac4b183c28023004400b8317099d017e17182e10e0e2c8c4dc403d82fa2e7c0248bad00be2c944a8814f0e0e2adc094817f173e053c55b8049145a017c5928707149e0b8c01e841517520c4439681b514aa2eb44018ba512a205ec5fe81450a4206cc0b1859d095e2604265417f945a2dac18c89350771058e0608bad12a22c945fe817f173e174439583fd0e2e058c1d187c715fa18620a7ca2d007a2ea41d58311082a003c0608049175a017c4018ba512a22c940bd8bfd02fe2e7c29081b3026a201c2cd81810b1e22ac3958611050a1a24300803b156e20a202fcbad02fe05f45cf804900be2dac05bca2d04d6208c24c405f807a2eac2108f2b1e7e2eb402480231db2003c0be8ff302f605dc0bf8db50ed62e7c7258f6901820bac5d4837709f60c444bd842f086210ac2e882550b7a350c10d80b7175200f40608bab02ee05ec17584fb086225ec1d18b9f03a601245d582e10756095413285d102ee05ec17580c10a42069c1d8875d00fa14ac391821d00be01744038a2d07560fcc1888bab08422eb41e18a33033a1f3c3ed884b174a053c0848879140a1b4421d82b103ea0cac0e641d3975605dc0bd80c112f609942e882eb09f62eac17083ab062205dc0bd82eb01822eb40be817f009214840d383b10eba107403e852b0e46017c1f98a2d061e2a843e78acf174a0f8417a40b79f721c1c5918a2d156e09ac5278a55036a126455387cf0fbe1f6c17181971f9e3bb45d280b703921cb42d7894302360eb444b8d330f0206444768dcb12b6141c2d486951e660d044a081ef0ac6179a0e6c09f0ff102be1af8a04807b00f405741658daa24e2057c17f02fa2dac515405784c60aba01ec0c1173e2af40bd817700922eb405788f511de212c5d481d3015e2ea4477804911ea212c1948bad018205ec5fe803d164a25444018657174a201c29081b3028a155c118851309660bcc25c875d03be2254111831912ae1cac4458057085e197201ecba911de23d4425832901822e7c55e817b17fa05dc0bf817d17560bac20884cf09461ff40b285bd04ca095429088110eba077c295807d112a088c39186550df60c2426c805f0a4e1fe401e81470f1a04544fd84b1039e0d740e641d38e0e28b413583570ba225ec5d541b38a1e19c44ed8656815f03045cf8abd02f605dc0bf817d036610540248b9f157a003c0bf817d0736148c5d680c102f602bc0e98b2512a2200c5d281e50ba2234a0d9c707164628b45278357124e2eac41481b283cb155428786a90ce2195c13083fa83a702bc0bf817d018205ec0bb8bab0367105446985d1099e0cc418b82e6815f2e7c55e817f02fa0e6c0248bad0366200c5d28951164a09fc12a8285051a105429180c1173e2af40bd817702fe05145d4853b10ae0c4444582eb07fa05342b783a3140a12bc1a788070b1e14dc40f865d136202bc10641b384aa1054060817b02ee2eac175853b175106262bc8210827704ec0f281d282c70a34140818e82b308cc0ea4125851a0a0450340f59fe611da078c243098901262e38048812b177c56d40538dba18f2024cbad01e2285c5d4800f024a014c4a68095174a0a6c02483bd04ee0c1c4d0875d07e22e7c10e81df0aaa1c5c07a8125001e2ea404a8ba500920a6c1de83f10aaa268410e87550b2a05140298bad01e2285c290844508660ccc5928003056220ec1ad8b0313620bf439d865081eb2cc416c8ab7025203d45988b9f156e04a45818a2d103a0eea0aacb3111720c9a07acb31107618641588553147a211a04ac00f024a03d413b82a30526014c07885b7175a19fc50b80c1128e15545cf8095175a2d0400781250182155414280f504ee0a44152829b175a19fc0788053129a285c5d48521092e20ec0f88147056226dc24e84b9096e106408a814d08561ce204acb310e0e2adc04a8129945e167a07ac05301e204940bf816317fa2e7c0948bad01ea2d02094cab7173e1c1c5d6894d001e03042aa87170dda13245a081f10252062207ac17702f60bfc0298bad0cfe03c450b883b0562)) (q (ReplayFast.packedGroup 6 0x28b445d82aa827f2dac1354135945a04d209dc389064504d65b5897c825b1f3c59187530c8101165d58951008904962bb858b0ae504760b58786821317bc13e8bba819f0e147dc40cd92fe0ab2059c0b31759032e175840d080902f65d48213039d02ce4b18b4103e102c6276831305ba0dbc1a240a1819a10c41d7409988560ff204acdc917422e7c6da84db0669024e516805880e33f9c7a98f5507a6274c31740658f8a18ba02ccab70e862a9a024cfcf0bb500f65a0803c802309b445f400f809228b4591800f0022151c1878bac807b2544588400f801e00f414d80110ba219b201ec049174a00f44018bac807b00f40248ba50f9e2eb4135403d97562ea40248ba50f9e17445b580c10ede2eb43608b22807304bc3944011802228f45cf8049001e00f45d480590e0e2c8c55b8a55036a26e417180391176161409483c30c760c6449a8b0d100e06f45d282a10392143c14d814513020194194811b031606ec20a86430e5a2a9c2658781038229ac04a81b880cb003c02c803d007201245cf88bb0c762e9414d8b23002228f45868ab70e0e04a43748070807301245918011147a00f404c809300b22c8c5cf870713722adc0088a3d036a00e40cb88251186163423a8329001e2ea405e80651756295401e850f0fbe1f6c42582a11042042c07d8109023620a40c881bb01821d143218177154e128c3c081b9074610c40e281c30d9a0544535814b0dd502661878bac807301945d68b9f00b22adc0088a3d007a003c374814505360124591870714aa2ea4290830f0a1e1f3c3ef807104ee02c44b384dd0c6e0f0c4ee859d0072260411b82f10415024e02c804916462e7c38389b9007a004451e88af012623d4425830f1759024e02c804916462e7c38389b9115e0194007829b002228f455b803d0dd201c41878bac80e328f428787df04ee13742d3406580922c8c0088a3d007a2e943e7830f175901660248b9f002228f401e84430126309c5d4852101322e940a28b25030212b41588bad12a20c6449a80a105360c3c2878981046227741788449088e0fc420f805900ca0ca408c80af082a10ec0388243047a02ca032c049007a004451e8093175202645d28145173e110c6138521164a060425682b100c902ce18888bd080216f4215834f0baa2eea050c16902390266024809310062eb2049cba901322eb4290829b015e05140498329175610440088c27088e112401e8b9f017a107c02f82eb03be01ec0ab87130fb6119423585830b0222540504099974a0124008803d147a05ec5d640939752148404c829b015e2eb40a28bab0822004461384470892110c01e8a3d173e012405e8311083e017c17581df00fa01ec0ab871306061f6c232846b0b06160402e809301431db41a280a1087502be21785c109dd028634484c503c5024e0a2829b157a04b40a086e913ba1674049820a81332e945d68011007a28f4024817a80cb22ec24c80c7126a0a8201ec00f00ca0a6c0248b6b018217440a2803d164a2ea42908011147a2e7c20a80bd0622215c29d888b07fa26545d6808b0746200c338872b142a1c5c3088173050a077c02c8231100e12842c786190d122eec04c8b9f03d627a204cc20d09f21ee4458855280cb00f40248ba510062eb201ecba9001e2dac06085d11756104429d8389071a1d7401e80af083d00f602485d116d603045d58ba9175a1dbc5d28801164500460088b23173e1c1c4dc80990332019455b8a2d007a003c0508ba50196143c3ef884b0e8a190c05940cb80922c8c0328a2d061e2eb2059c2a10b4e03ec41440a1809201945168b230f9e0c3c5d6409980ca00445918b9f0e0e26e41718a2d156e295401e8049145a0aac28783c3100e003c5918645174a0a6c0a28981047209dc3ed87df0e8a190c2e085bd04fe2ea429084af013221ec26589ab06220504205872c80cb01945d680491176003c06085d1164600f44018ba9174a04fc06540658ba22dac0608bab082201943b083ff07462eb40088b23173e1c1c4dc819915f6003c2e8803d0182118455b8a2d036a29544b482a10166033c14d8ba50cfe0282032c04916d62eac208800f0ba200f40608b23173e2adc5d6880117522e9429d80cb03fe0e2403240cf824a09ca050c29301421522059c125016501761ba8174802b28b424c40139fe60d2a004cb3d00110046516803d173e00440a7805d173e2af40a7801103be2eb401e8049001e04d45cf8abd029e00440ef80150026003400780c1175a00f40248411071a058c14d807b03fe033c0a282790c8617042de828d04fe2ea42908879027614844038741096621ec0a6843508560dfa09dc3c312ce04b415087db061213641be878d027504d65d58b25100625441878ba50632143c14d8145030222543218525086a00e409a405d80922eb40bd8ba503fe0a6c0a2817d00922eb40bd8ba5001e0a6c06081ff04f209fc00a8013001a033c2de85c100f6017c5918ba907560c4402e858f0b3a1a243df82f50856207a0becbab164a06044c08ba9075601720bdc7cf061e2c8a09dc13b1469058e5d68049174a1f3c1878b22829f004400a8013001a003c0608bad007a01242e88b6b019e2e944018bab12f62ea2008cbad007a2e7c024800f00222c944018951174a0a6c0a2814f001e030401e8049175a00444018ba50ba2) (q (ReplayFast.packedGroup 6 0x304192888b015e00fc00683890e92058422181c703f204ec5dd858f02ad05860608b9f0806003c5d087430e0e2c8c51687091372063430e826e82af02bc0a68443014612bc11b8143030e0baa09dc27f11e5028e5dd8247079e028a096cf6917520c945d28bad173e030420a88e91092350c0ab805f027604b4338831f005a0d541a141579db23bb40078b9f1b6a1dac52e8dc900222e8426d88ff0532225c0118ba906ee16bc5d680c102023f3c7108ba51e7e2eac79484a7052227644768e4b0c8e007c4078693059e24947a387dd1296033c2f18587120a38240b3412d818223a420a8325001e2e845cf874304b6017c09d87490e5a055c20182a101e62adc3838a2d069e08cc09c89c511c20d92092cb9f157a11542ca820117520c94057800f17421d0c06080ff08220e2c1eb8283024a101435886110c0a10ac2bd8707145a2eec4e289f1044e130c09b884b095e05844274129974a2ea4000c4150402145419280c1025208fc130826503a20e5c00080790e9104a65cf8129082a11541008325015e03041c5828300be049420286b10c22139c215857b080e104a094cbab164a11542ca8201064a003c5d0874301820a8c55b8707145a0dd44dc89c513e20b8c09682bf0806060c0c2874905fe08e207fcb9f17562c940e540f9973e2af45d68a170c0a088c0b0867b01f101ee16b84430a2a0c9402f84ed02ae017403d820c81972dac0078ba1027e28b43ed81ba816301dc5d58b25082a03040808325001e2e845cf8743054603cc55b8707027e1c6c5168375046626e40948807138a27c4171884b025a100c26b820a80ef105406081010a2a0c945cf805f02761cb4065844302ae0e3403b807b043a129405883f301fd032e1928415173e017c396813b018204040078ba10e8603cc55b870716461c6c51682a3100e27144f88233025a09c4201834f0306032a138cb9f0e0e04b41b28403050e132a07fc13d01fd08ce5168ab7082a003c5d087430182137c269823304e10a8e20a800f17421d0c0608ab70e0e26e417182f50572135c20187e485432e7c02f84d506850a16142869685371a842e44273851a2194139429781e61c1c47286c28027203c15e88a90025029634980a4852b350c7108ba1173e136c6da8dc90eca34cc16442918fae2db42e485d312b102ee5a087cf0cfe02ea143c07b0e910a0e060800f17421f2c4c2427d8be2236c0e4427988ae067a13bc92508ad09be457884a84db21b44cc42658b8a055a130c595088a1ef41e4820c80e717bc4c0406f827a01b43ad893b0a461274037807303490566359815884ab16dc280423f90a60b543e1423980f208e2096c7c7027207bc470823680b304d45918a2d16d61d0c3dc8ab71452126402c89c50dfa23e456a812d1096209458988c3037a165c32c420b8dbe18142ae40cd91da0332052c315014a067c10540b796d602da11cc4cb046f12bc1b2813d139d03a603f85e701d20a343bc423391aa29a44144231973e2504489807f0f46149c143818a845f02040c54221973e2b0c3d2852683433ca47258589120a08842b8419b8e220722019cbab164a18bc4a08667136a25d4019837507d2295a01acb9f050201b401a83e6831310a427f85b9031105be01b828102d605bc2a8415f806e10844d3872d122e0cf40e786890342066c09e815e83bb077407a41cb957a05fc0e5401f9c422e946e48b9f1b6a007c47f85ac8397072c5d542219c12025210dc00f1b6a1dac52e8ba109b63724522855a84332e7c3808854842b3ca418d869304273ca414b8380819b029449280cc841b1ef437c40cd819a082a06fc7750a8902ee06f80db01ae222405d41cd88f628120e5c9ff0a5105fe2a78b9e803f0cb46e48ba1173e36d426d88ff123500766a188ff1a66059c348801d0ae2350c22e801f02fd06ee59187070c0a2b2c1a881bb0dad05465a08150831b1c1c35e8acb0c3e0632065c1850195070e3ef8a7283771f7c15540cf8bb6070c0e682b704c6072c7f380cf05f1002e136800a823b0474441419f8c8e033425381ba82ef05dc5d5415382a6067a0efc3e303bd03c6078823884170f8c4078056840b0f745d041f788fe15fa0f8c2cd0389015e45482c700ad07ae4a5801283cb175c4a580578372071402b41e383721f7415b868701ea098a0efc6470bae203c0dc88a9038a0d8a053c8850fa617fa038c70d0d0e06cc07a85e300e2029a0e9cf69101e3cfc0e941dd8d2624dc49141bb9e5624920d9c1c301ea06cc15b81bb1fce033c17c41d796d602b43f541d391523d1c0e287dd03661a1c15b8fe7037502ee29681d50e2a20ba053c1b303760ada052cf3f034d028e05380a5014502be28e829f015d003600680ba839b3fb414140f59fda03d20e5cfed090d07167f580f483873f147ea41c19dc60aea0ddcff3074906e67f9829483673fcc23941a786160aa20cec3ad055106664c785b2832324dc79a418b94462e72003c007175100be22d802e829f1cd40a740b1816207da0a2c5c5028905fe10a86f080132864004417d96322cdc58b417b97562cc4465414588aa05120bbc8b1066d05d658c8b37162905ce16d830c82c70dcc10640998622102404c415b9dda056a0abc74903a105463e789ec807b2c943e7803c829f20ac29a414b80c61fb209dc2d302750516189844a8283) (ReplayFast.packedGroup 6 0x3c5cf8db50ed629746e480111c423cfc5d0874309b63ee40b38015132622dc5b58e4b1dda3da442489430b5e350c4ec895b003e34cc1f182150d260b244078277120a22a47a385870bb601c200ccba9000e01dc0078b9f17421d0c0608985145a12645b5400780ee003c5cf8bad17522e84060810100422af40bf8a2115a62b540258fcf00ee03440108027173e003c5d08a210a462af40608ba90e86104429d838d000e28f42248603154219cc5b6888b075e0064234847100b900665d6841101822ea40808ba500b6143c591846908e20064346802d04fe0d1c42e834f085a0b7a02dcba5175203043088018800f03445d480c1082214ec1c4838d1f9e01dc0108027173e003c5d08a210a462e9402d850f03fa19c4339888b00ca392c0038ba908222e7c55e8bad018204045d280af001e2e843a1870716461a34142802d041a2174074827f13d2045405187a709f2058a02dc0d1175201dc0108b9f001e2e84510852300b6019472580070621016e02d8ba90621012e5d584f1164a15bc09b8a09164a003c5d08b9f0e861c1c516801b8672012c5308304803310445d280af08da11a42388211005a0d1c1b78373069e1a242c7842d0146073a003c01b174a2ea47e7802710f2193c5d6800f17422e7c55e817f07b60d2400c801b1b6a1dac52e825914823cfc7768dc90022250c5d480a11a86007c41981990182222c7e78027070a3da45d280af1c42136c699805f00ba0a1416484f91266090418a8279101e0b3c2eb81b91c120adc0038263032207c202dcba50182003c5d08b9f00ee00845d480d100ca18441d783a3111610447e780271442148c55e817f175a04040578707164628b402d880701620ac4502847b029a1204108405b9f9e01dc0688021004e2e7c0078ba11442148c5d28ba9041a2e7c55e800f174207bc09b80c1075e0e8c5d4841102fe2eb40808ba50e861c1c00a8b23145a22d40748a5900b6019c0d581b70f2e08d42a083590cf625ec0a38afd03b61932058c35902a62962032c2f716da1a02013cb9f001e2e847768bad157a05fc1ed8f691b6a1dac52e8dc90022388479f8ba909b63ee40798a2d1c9634cc4e489f104b2250c5228f2b026e298c2ad89d902b61d941f18647101e22a42ed81b9056e098c0e280f512261a1c1a487dd1e8e249449982c91092350a010c0d11ed22eb40608ba9020201dc7e7800f173e36d43b58a5d1b9200445d084db1db210541bb83111092008c6a188ff05320ad4032800d00be1cb407380210c060c74234402180ee2eb40608ba9020203447b4837710920c4420a83fd00ca3f3c76c8d430046003c5cf8db50ed629746e480111742136c47f8299056a017c39680e7050a14ec1c48ba5015e0084338872f005a0d4c1a78355140a009c08a83f304a220e2010ced90046003c5cf8db50ed629746e480111742136c0688ba91092350c47f8299056a030420a853b01320c441bb8f69175a040403b8ba5015e3f3c3a1800d00be0e2439680e7050a03e401088070b1e2eec30887d705ee2db458540659db2008c0078b9f1b6a1dac52e8dc900222e8426d8d4311fe0a6415a8fcf1c423cfc5d68bab1e52129c14889d91c96007c18d8647101e0b3c6998eed0d2624947a387dd1296033c2ed85e30372161c15b890504c60a541648065038900861428ba5015e02c4010807f00e6028c0a1827f017d03e627c886881cf003c5cf8db50ed629746e480111742136c47f82991e7e2eb43a180c11f7203cc55b87071c96007c77688330d260c540d3827907c6203c45485db03720adc1318231038903465d6800f17422e7c3a18077016d02c63de83110756083421d8523128a040a03dc3ab07e60c443de84af041a10ec254851102e501ce1888ba50f7a12bc21d84b900e501de5d28ba9015e2eb40078ba1173e1d0c06083250a2a039c5d28bad00ee04a40924077801e2eb45d0807701fe2ea45d680c10202003c5d0807b100e03e400b407b973e2eb45d280cb175201ea03bcbad00ee143c09f4077974a2ea45d680b1075613d4122844300ee2eac2538f3f1dda0ddc01185af1e52276459284151db2030408085151f9e003c5cf8db50ed629746e480111c422e843a184db01e62adc38d8e4b1a66201c4a1821b0f7a083434982150c9e24940d080d1059e382404a8571120a161c162894b019e0a246a18105011e052c51340e7911600fc1008455130a2eac4a88b2500022af40bf8207076625bc2708397072a1d24201813b09c60554275814d06ca1e54158835d05fe05a4168403f97520304192888b174a02bc5d6800f17422e7c3a18101025a2af40bf80e70a1e07fc51b803f175613c45928c5b1416282432b84950d1a059c59e844307260a441028147073e0da425b84b90e9219741db40e7975a003c5d08b9f025a2af40bf80c117520404192888b174a02bc3a18161175613c459282fd0836316c5058a0909c21cd41d18009052218440b3844301ce12e40a686ad04221202073c3650a6e2cdc1cf8393040a2b4c24a83050fee146201fc1fd03fe300c28780c102020c9444580af001e2e8401f838905d61d240c38273031a110c0fc80e7100e163c32e83b705ee2db410140e788860c940fc81c708221454060820d02ae01fc13f810f01cd063655e8707164628b414b8873089d059e38389b882c3)))) (q (q (ReplayFast.packedGroup 6 0x2e845cf80010f3e07d43a1805f17522adc4f483110432003412740138026003c5cf8ba100021e7c3a180c1175a008433b86b9000a21b4435802712a22c94496892b124e09743da8990804f003c5cf800117420084260879f000a18740608ba50e8619dc1db86b900262eb44a88b251752009c0c2850f0ce21a3424a8369028e0812013c02702c22c9445c892b04ba0f92013c951164a23c44ff8b6b142e27e418c869b0daa1da41118169115a1fcc00b8997132100860078b9f174200043cf81f50e86030420a8ba906222adc51689e90432006401d88d509ca120a00cc311082a2e7c0078ba103ea1d0c0608219049a00ec14681a90c01004e5d584111e563f3c0078b9f1b6a1dac52e8dc9002238845d28ba100021e7c02681f50e86136c0608bad1e7e00642608677000a392c1db8655045e187412c8943148a01fc03e8e090ab6034c04a82c10ae20704476819d1752004c060818503061d244bd82d70195004e7768933124a067c7a380131ed214ec407839d059e3d4c3ee868f03d500665d58411001e2e845cf80010f3e07d43a180c100be2ea41888ab713d20864006818a80272af40078ba10e862dac46283d90446212c413400d807601fc463400b862210445cf800f174207d43a180c10432093401d828d134e217421d400796d628b408c8014800b2e7c55e86388003001c5d68005175600044018ba9001e2e8406084150622212445e83fd07320e8c5d6867f11122e7c5a080090ffe18640d182fd135e26cc31881330d96014c31a4007800a2eac000800f173e2e843a185b7175a2dac05987eb05fa23ec34f8148800b00045d68ba9018200140008bad035900164c2876f10022c8a000c007000223d447788f1001e2e845cf8abd02fe0ca45d28bad17521d0c0608101109600142ca8985175613c459282fd0836316c4878a0b1412081c39a855902ce088c44a83090df600240a381790a4e0a9c257886b0ff60e4c25f80e0800b001c00088ef11ea212c5d680c1175204040078ba1173e2af40bf8743146e002c003800111e200fc47788f51096003c5d08b9f0e86001472588650fea0bdc41e819306121bec06f400b975613c4592890f1416282432b8207167a22541c986fb0a4d001600380011dda003c5cf8db50ed629746e480111742136c4788ba9065202846a188ff0532007c419800b0586298c5d6800901820ebc1d1863f08223f3c01f8027070a23bc47a884b020228dc7b48abd02fe0f6c7108f3f0e861c1c1358d3306ee2454484891116b2066438482210a4e21ac18288a3059224cc18a8279101e0b3c2eb81b9056e098c0e2894b0fba3d1c4928f2b075207ec3728a2680032eb40098ba51752003451288151e7e0f5c7948ed90172003c5cf8db50ed629746e480111742136c0038329082a00642078d4311fe0a6415a89d9000a3da400083ab070a0ddc7e78e210e862adc3838d331dda15b41148693042a24944078f47059e1f742eb894b0366178c2c38905097a392c4328139049238242b44019974a0f5c5d58b25031211142ca82010182040419480af16d623ec47c884b003228ec1848021162e051c1cf80a9015612ec03940218312111420a80c103ce28ec1848b17073e12e40a6868908561cbc17d401991f623e45d283d703362eaa006cba900260e145d68ed901720ddc20a800706523f3c0078b9f1b6a1dac52e8dc900222e9479f8ba10e8603cc00c8e4b016e250c7b4840f056a350c00f82b3005a105406083fd117a222c05782e1050a00341c480f90036008430886710e5e0c741a9834f039900b65d58f29094e056c0cc8647101e0b3c2eb81b9056e098c0e2894b0fba3d1c4928eed0d2500865dd858f014601ea00dc469063a180a009cbad01822ea40808ed901720ddc20a800706522e940578fcf001e2e7c6da876b14ba37240088f3f1742136c7dc8ab70e0e28b45918a290f7229540cb80130002006c5d28201164628b45cf8707156e03045d481010652003c5d0874316d623ec4ef89f513ce290c447826d10962b540be80210cbe0a745d58717031d00860ac83a10c9a1e143c4861a80373da44c2888b081e2eac7948d43094e34cc4ad88ff1dda08a414c85af0d2608544ec8925101e0af445485db03a63f8421f8033098e19740f7802d09c9004e0038329175210545918b9f145a1ee4171872d14523ee476c80b906ee3f3c0078db50ed629746e480111e7e2eb45d0874301e6392c4a182b5003202dc7b4840f1a86256c00f82b3004211fc18a81a700963cfc5d6801b04f2004a025c21307c62eac794880f094e07dc4548f470bb6078a016c03b0c6900866a18b9f1c42003c5d084db1b6a372469982c880372e7c3838ab7001e2e843a180c1046100665918a2d173e2adc5d680c117520404003800f17421d0c4608a9d151a00fc3ed81c2800f2eb40078ba1173e006455e817f174a001c03b8ba90e8603040808a210d0a2b4c56a802107ae01145d5856f026e28245cf8707145a006a010cb9f157a2ea4060800f1742059c09a88b5130a05c409b4019800e2e94100801917562c945d48311082a01dc0578fcf001e2e7c5d08743018200840c4802d00ee003c5cf8ba10e862dac00a402d813214ec1fe84450622105422689930a4618440a68795140a0bfc1a7872e80432eb45d48bab094e3ca476c80b906ee) (ReplayFast.packedGroup 6 0x9ec521804d11f623e43e980a70e6e0ba442e82e5006a219c413850909fa294437981c902122b5436286ff041e03140da801902b101360008005006e2ea4060800f1742004c4c28b73145a0c4446f84350a1200d201dc013001e22145d040318dc223f2010c00f17422224010402d966203044a685ed01021242010cb31175a2ea400082810182003c5d08415006e0c4405a853b0ca61014056894d04aa0e8c2db867f01de109c0bd80c702ee13944f28997024600660fa82df122e0cfc17185090c49004e5d68021003200b40098ba4803300145d4800117560064029402181820014000828100422eb40188bad01820014000828100421afc01d8ba90182003c5d08135082a14ea01dc00f174200045d4800500320304140820104ea0a4c30986bf12ee04040108415006e0c4445e8653080a009a018cba500a60152016c1f501820014000828100422ea4100881b0d7e006413a8611053e00b402d804d0182003c5d080050402184c5928ba900020a045b589ff007624e4018869f0d36192c1118445019205a426c87330562148c329841914090136026853a80b70fbc00b8079045900b60008ba9164a07d406082810cc2105401b8311005a139416f404d88160a2c026898d083215d408684cd03e60e0a02acba90182003c5d08415016a14ec2db81d680a72eb45d280c1175200145d5898503590136205828b040203042ca844508321ad4266820d096a01e417981b080770304100861302022dac50b890b0d3e1a6c1118595131a111426c8523041a01e419082090361009e5168b6b06222eac592803b145a2dac3ed87df1042009a01dc71d004e27d44ef88910a61009e2728499086a142419f82df069e01ba00cc0c105020edc0b74017882a00dc18888ce800b2eb4079800f174200145d680bb174a03045d4810100020a041db881b02d6005c00c88f112f6009a00cc01706520004060800f174200145d680bb174a0a041db816b10362ea40fa8415006e012c4bd8bab164a00b427282de802f10540078ba1000a2eb405d80c100022ea45d28101003200ec00b81f505020edc5d586610a7605ac14080c1006e1adc272805505be1eec042895e802f2eac5b580170632059201dcbad001e2e8400280bb174a00645d58b25000203045d481f50502105401b8311005a139416f402d8c02245c19f82e30a121c144d640198002030414083b702d6206c01682eb007500165d680f301822ea45d681010032001447788f5109601345d680c11752040400c800511e20004416881b02d625ec013404d974a1b045914027921a0a040608415006e24440754005804e105400c80c100022ea45d6804b0a7620b400283ef0f76015424840059db2008c725800f1752000400c8bad009621246a1832d1b92030440d882d02d625ec5d588030022250c15a84a71e521afc7b4837702023cfc7dc8fcf009a00144768eed112d009e5d28026809723ec5b588f9109609aa00ccbad00322e940608ba902021f3c3608b22802f2eac4ff8b2502d228e44568017132e247a01fc7d70eae2dac0048885077e1a84129836b0a1900b65d48bad00020304079802d105a206c0b5897a80332eb400c803f17562c944ca80010502105401b80c10ca61cd417e803f17562c944ca80010502105401b80c10ca61cd40078ba101e6216c55a86bf105a282c490892b11fa1d6c370839b0c6214bc3d587b4807f000414080c1175a00fc1c4838d0f760edc079403f81822ea45d684150a7600b600080c1001e2e8407986bf0269006602e801900b61d8402840199db2008c7258001105a05ac40d804b175a0bac5d58803001e37245d4803f1092350c196801112860ad420a831101820ff41d18f69094e0a0401b8653164a3ca479f876117421d6c35f802d06ee01945ac804d00ce148c00c8fb90c02140c1a7893f08e2014a033cba100122eac1cd8509155a053c1bd82fc80cb28b40048bab127620145508ad30a122acc0a7836705fa266c36e897280bb2e94013c0c1175210540138761175a28b40a840278f9e009a02dc7d717521054060802680a7121450240199dda3f3c44b8018809b00041408415006e03045d4831109ca00ca01fc0010502105401b80c1105a05ac40d804b05d62eac3298b25175a003c5d0875b0d7e00b45d48b6b007e1c7c287826a807f1d841888037082a00fa025c00f17420004416875b01821afc0168ba9062200dc20a8281016a14ec5d6810100762eac5928653007f2eac5b58a2d0e362a84284833b029e0b8c44889e507c900ee0078ba11752030420a83110a762dac000882d02d61d6c40d86bf006e0a045168aa10a120bb2016c00f174222141498ba90622000401b8415050203040078ba10d7e20b440d86230eb6143c3388a2d1646009c3b0808b0112021432b82ab0e5a0cec1a1880716d60e6c1fe852306aa01ac27280bc804f14ec09f8bac8043159408e401991da00164ec81de800300040028bad0027003c05d8ba0801b2c8c010400580262e945cf8001001a003c5d0879f000a1d0c33b84c101822ea41db8bad020203040078ba1082a093c4958927062208bc3cd887d071622741c88749026900365cf8001001a2eac5928ba90042006455b4021862210545cf8701001e2e843cf81f50e8603044dc8ab713d20b8c10c803b09ca231a006c415001e)) (q (ReplayFast.packedGroup 6 0x225c7dc8fcf0b8216f419d8917086a0dc40258f69005603343498507110d000e0018415128200ac215837102220f1a015c00301aa25042b1883880333cac1bb8ed90022250c44b88ed1756044c5168fb9062200dc20a8fcf0cd61a3c00c83d310c2037479f8d430c8e23fc15e855b125e015a012cf2b000a2ea41bb8ed90002171c2e88bab022609ac2e5800f1dda03cc72587cf1b92030420a8281006e002c6db876b0622269c01480111286225c47680230b5e3ee41ed80250002171c2e88a2d0622003c5d084150b96030402584350a120cec1698012804b03747b483e31e7e191c40780248053372419684171a8621840f440259dda1f3c7108fb906ee1dac7958ed91f9e015c45481e11226012420b83870372350c15788ff04c6246c04e81dc80430ddc00085c7004616bc4ec83e31c422e947258311082a3b642e585d1001e372439682451226015c407864711da225c4a189f31c1209a2009c03705020ba43dd8034801700dc14080010b8e17042de85d10182017c5d4831111ee0654079826b0a1e1f3c3a88ba5051e21740af4005975a00042e380051c9603ca002c0010b8e17445d680050f9e09aa002c00f17422e7c5d6800b000a2ea43d18009001e2e845cf8743175600042e585d1156e1c1c049801b0a322b4c6a188e30025002e002800117562e7c02f800f174210542e085bd018200840fa80bb17520c44005872d0a12085c3b682f5002610ec12b8d4304fe049a010c0010b8e174401087cf04d500865d483db17562e7c00280131a86006e06080010b8e0c4421887bf174a0a74048805f082a1cb40078ba10e86172c2e88b23145a2adc13580b70036283c2ce850f116601d443c86f90fce041c047804680273b6400085c70046003c5cf8db50ed629746e4801112860ad41c28ba10e863cac7e785cb0ba2007c18d80dd06ee3cac76c80b71ed23bb479f86930c8e24944078f47059e1f740f240058002171c5d58b9f00be003c5d08743082a172c2e880c1164628b455b8707002a059c5538a2909a229540cb8ad317522094006872d1186168c23784751202099c00287a3023619e405b8058800b07544708a6b037e06f41e1876113d60e8c0ec8bac80030014010838b175600940098bad129e003c5d0802910fe2ea40008b31082a05144c1802e804b2ea41888001006e10540028021175a003c5d08013005221fc1c58bab004a0eac300802b05fa004c0148ba50f9200145d48001001e2e8401686c702ba21240978b73053500b65d4836f000a11141888001006e10540148ba500420e541cb87bb175a004c14080c1012e0ff41aa834f06a613942f587a080572ea41888001004a140c49f82e3000a0a0420a80210716030401b865307320cda012c001175200140a28281082a00841c580c1006e194c5d6800f1742004c014887f174a0e541cb87bb073200ec01680d90c620094363898701ee23f2012cbab16620c4401283fd074600aa016c38b17562eb41978753166205141888395072e1eec1cc82fd02ee0cdc077883d05c622dc0ed86330686075411582ff14f2087c1b781ef02560104012402b91fa027c021402980020a040028021072a0e5c3dd80c1040209ec14f813b07162eac5d6803b001e2e84009875717521654016894f00520a2c22283210362222c01586c5029a013c257814707be15342918a0506ba138401880450f3e1ea2014c00500422eb41c5802d175622e455a8595164a004c000839501820a041cb832f0f760e640078ba10eae2ea45b684150ac228b404683110596236c2af875f03b600ac014827d06c21394449877680632e8424f87b1035d00be002802107162eac45c8ab500262eb419783990076000414080c1001e2e8401b865301c6185c17e8911004e217c34e8636805b0004140800501822ea40168a2500a900b60008281082a0014010838b1756030401b865317520514009831104022c945d68395072e13a419787bb02760e6401d800f17421d5c01283fd013200b401780db01ae0ff42ca87bb174228f4636842703b618cc180875f086e050c3cb852309561e441a7848c805f139400c402d8b2a00b4001849111fa1394370811f0242021c041402d86222eac17e80e305c622dc1a181d506aa0d4c1a781ef005e01ac16f402586222eac197875707d62dcc3508027005a07d447e84e500320b7c518834d1042009449d8523044900b63508b7317560bf417780e3029e277c47e88b70a1218dc04f8532804f18c4018861a80432ea406080210a761052010c03f175600844a68bac80432eb401f8bab00022ea40098027174a00844a782810182015405a81f5175a01345a04021804e2e9401f8bab000200840168bac804300fc0108baa804f00fc5d58899007e2eac00280131752000414080c1004e289402a894f1759009e5d6803f1756004c4a7803f1756001459280130076003c5d087571752000414080c1082a00dc18880b5028a194c0298311080a009a02ac061002d014e51684e500310136350824a807f00fc5d280c1175200144c28bad035900fe0608ba9000a26145d6896317522eb40028013018226145b9800f17421d5c516804d11e221343eb817d007d01360608ba9000a26140098411001e2e845b983d7040228b418886a10db210ac1d18b23015e2eb43ab8001050200dc061816f028a) (q (ReplayFast.packedGroup 5 0x23c082823b00c603b2006c451067e0034005816d011e0a743448247047500261408415018200dc0008ba5001207fc2728037082a0c443008503174a0a042e085bd002e0034098858f03da0692005c0010b8e28b42e8800f00062ea4155850f164a2e940c08db70622001401b8281082a17042de80c11b92350c47f800b0a120cfc272800c80172ea4001800f1a860cb40028037050210547e780c109ca002a006cba505be04f4036825f01e1002e7dc83770002171c01185af1e7e2eb42538ed900a2392c0078dc90022250c44b8199082a28b42e585d1174210d40258f6907c60aac18882810182002c17187030b22141c4438693062a191c407805700660ed435b400b9db2225c79f8bad06ee1cb448b894106de07a42ad80a4800f2e9400180010b8e3bb40078ba10522001c5d48311000a140c0008003164a0a04060893f0ba228b423881810f7a0152003c0010b8e000c59285cb0ba23ee40b38141002a001c17188b110963da40858ba50002174400185c70282143c002828117520c4449f81950ea20a741498415122e0dbc7e780c1001e2e845d68f3f094e002c0138f290041002628183ef006e0a0420a80c100721eec04d80e4800b2eb479f8ba906ee003c6e48db50ed62e845cf84db082e000c00085d10b8e00f40088951094e1d0c0118ed91f9e172c1488e4b12860ad4002838500123bb444b8199001a2ea400085c7173e000c2e8803d000a006a006cf2911da191c05b8f69101e0b3c2eb81b9055e098c52281c50ab624c44a540099e7e000c2538ba906ee003c6e48db50ed62e845cf84db082e00042e885c7007a00444a882911c96250c76c8d43003e0acc7768693062a191c01182b5033200141c28fcf0b96002400085c7173e003c5d087430b9602da004cf69101e0b3c2eb81b9055e098c0e2894b0fba3d1c0c889051c422e940078b9f1b6a3724704801c800b00042e3800f174200244a88b9f0e862c942e585d1001a059c2318a2d0126005455b870702ea22dc458884b15a6046c07d87a30d561c2417e86670cea21b423381590a79000e5d680010b8e00145d58ba9022603cc72585d104d61f3c0078dc9018210541408037001636dc3b58311134e00a4008894316463ee41bb8f2b00463b647e785c10b7a172c5d08eed0b5e225c00c802501b2204c01582d30006003c5d080010b8e28b418885cb0ba2030402584350a12004a001cf69000603343498507110d00ae0028ba90622105401b8bab134e003c5d08dc9018200042e885c70b960a040058db702262c8c0798e4b04d61f3c3b58029145a3bb41bb80230b5e006401280d910263cac76c80111286) (ReplayFast.packedGroup 3 0x5d18b9d0002003c5d085d10b8e172c0018bad143e09ac47a88ef1095000e00085c70006001c00288031759001e4a88bac800b2ea4002800f1742001c3a180090002171c0078ba1000e1d5c5d2875b000a0a0451685d10556143c3a8829d0e863bb40054007800e2ea40028009000217442e38003145a3bb4155850f164a2e940c08805000e2ea41888005006e0a0420a85c10b7a2eb40068bad1dda00042e38a2d0ba20aac2878003164a2e940c0880517520c440028037050210542e085bd0182148c0058431053a0e1c0088ba5027a01a43be80fd047a090c08b4011844a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8086000004000000000009000000000000080084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8086000004000000000009000000000000080084020000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8086000004000000000009000000000000080084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 103, 156, 159, 206, 229, 230, 235, 243] 0x8086000004000000000009000000000000080084020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
