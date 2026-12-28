import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a433849) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x17e2ec578ab)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x117197) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043e841) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1a233c668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f80e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ea2d452895) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4e01c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x104159) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ba3544e895)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x1422744d88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe15c27847)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x103175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb6d66234)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10616f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69857)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x20220438841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de39c678c7)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3446688d)) (.fork (leaf 0x10616d) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a804)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee35c5b897)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10215d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x79072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x85)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1131a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744a815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb155b2b4)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac668cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11d80a)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb5563234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128820))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1be35c678c7)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xd219431825) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc05792f0)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x105175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1da394668c5)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2d452895) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x87)) (.fork (leaf 0x1762b45582b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x101147) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x102175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0x10416f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c69897)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3446684d)) (.fork (leaf 0x10a16d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d639c71863)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x122894))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f63cc758e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x114197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10c16f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131e3)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x224457443cd95961ba45be86e6878b050c0f943c391022e4443f436186c22b521e0c3e9167a0faa1d7cacb0f5e1b141d743bd89362b721ddc82f07671fcc42e43af9596151c51186e8875b083c1c08809110d019e56c83c7079e019c1fa820287572b340a0845d03490e1e0a083e2870b0c4c1878202835306a456643838f0e0e06449888d041d0dfe1cd83738996125a1aec91106b90d860c788d906bb2454107435b95a2132c03981ec86af03dc07c820286a32b44267807703d90d362678496869322cc45b81f2831f2b5446a818f11b10ace257874c85630ac4159820286873d5c7b3426f84de371219bc26f1b850cc61378dc0865b09bc6df432b84de36f2117c22f19b10ca61178cd6864f08bc66a42ff845e334a17dc22f19a1051e0a38cca85f3051c66442f7828e331a17ac14719890b860a38cc28487090c65642d9848632aa16ac24319510b4e1218ca6859b090c65242cb80163272164c263188d0b1e1318c448577098c62142b984c6310215ac2551849096e12d8c148557096c609425d84ba301a132c25d180909065fb826504822fa2154c26517c90a76563869885372b0c33d4299958e159214bc07906ea03a2147cacd0e1e2d9438642718e2619bc377426f9b7200046dd426b995e19dc65842698ee21dcc3ba8777041e22a44568ae8834b0694566402781d2009c077425f92ea25dc0f94259983a307c12bc5a3159d090e65082191945051e65f8cc1028b05143498ad1028e2b6a0a2cacd028a2b6a118ccaf164632c2117cccd043a333a116c5e115a5036e6468c8b18c22c72066c0cd18ed002e0058c8718ee08a4005826104c6321c06d8c37188e3164005826304aa321c06d8c8918de31c46308c55188a09a461a422998962c6c62640db98ee30b45878c2e801709ac06d82631892098461d825f1856096c60d822f045a08c412182570452002c7b28f631755002e0058bb8845308a45e3425784ae2f42121c24317bd08c61188bee845b08b45ff422f84b2303206dc26304c2095412d825d18ba317c6258c4d188e30dc61c8c2d184e305460380db048208bc5f38be917c62f5c0728bd481b72fdc06d8bf084d7098c130825518e631d4630826718b2311c61c8269984a30745848c1e84cf31846258b17189909961328bd3042a2f52132c22f17ad098e61e821b187d098612a825f18510956130826304aa09041178bf917f62fcc5f38be917c62f5c0718bd484c70974604426184b6305a12fc25f04ba0964605425f84b6306212ecc010006300a12dcc0f042e304212cc22d04aa2ff2116c231045a2fb2118c24304622f72121c25704862f3a12bc25704b23d8c7b08ba884b3002c5db425784522f1212ac22d04822faa116c231045a2f6a118c24304622f32121c24304aa3d847af8ba684ab002c5da424384522f0a120c22d045e2f62116c231045a2f2a118c23104823d7c7ae8ba48483002c5d9423184522f02117c22d179208bc1188f5b1eb22e82118c00b175d08be1148bbc845b08b41178f5d1eb62e8a117c00b176108b65df8229958a2eea005cac1175900260048b5b0015089e0048b59001508960048b570015088e0048b55001508860048b4b0015001e0048b35001500160028af9000d08760028af7000d086e0028af5000d000e0028af3000d00060008af1000508660008aef0005085e0008aed000508560008aeb0005083e5638ac315c9080e5628ac115c507ce5618ac715c107c65608ac515bd07a60058ab90011079e55b800a83c32ad400541c9953a002a0d8ca550015067e4158006833b20a40034197904e001a0c9c825000d063e41180068317208400341879032001a0c2c7eb0005060e3f4800283031f9c001417f8fc6000a0b7c7df001505b635b800682d71ad400341698d66001a0aec6b1000d054e357800682a31ab4003414f8d52001a0a6c6a7000d052e35280068293198400141438cbe000a09bc65d000504d62ea80068257174400341278b9e001a092c5cd000d048e2e580068243162c001411f8b0a000a08ec583000d046e2c08006823315fc00341178afa001a08ac57b000d044e2bc8006822315dc00341018ae6001a073c571000d0396298800281c714bc00140e1800e14b400240df800e14ac00240dd800e14a400240d9800e149c00240d7800e149400240d5800e148c00240d38006148400040d18006147c00040cf8006147400040cb8006146c00040c78006146400040c58006145c00040c38a0e0022060c4fd001102fe27c8008816f139400440b589c20022055c4850011029e2418008814b120400440a3870e0022050c3810011027e1bf8008813309a4002408984ca0012043c25f0009021612e8004810708a40004081844a000203fc223000101f610e800880e3086c004406b82a60012033c151000901960a6800480c7049c000405b8246000202cc11f0001015e08e800080ab046c000405381120012028c0870009013e04280048093020c00240478102001201dc07d000900d602c8000805b015c000402b80a60012014c0510009009e0278004804b00b4000402380560002010c0270001007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b422c5c751159d16263a78ace8b0f1d5456745858ed22b422c1c70d159916063788aca85bf0b7c56a457f80021fb2280c0051059089e1138500867b0cf456b433b86762b5a2bec33915ad15ee10d85d68af3236c56a457791ae2b52115c001045515d646c8ad4844308844ab43c7878e2b62094c21902510b9e1738ad4871308841c442e585ca2b522b9c21700b900be10a802e835706ac56643cf879e2b621e5c3cb15b10f261e48ad887cb0f9456d43ed87da2b6a1f5c3eb15b5069e0d38acc82f705ec565417582ea2b2a0b8c171159505de0bb8aca82f305e456545718432198a0f7c1ef15a1087e003821e8adb266456c454d8dde2b2a2a5c6e9159514264cd8ad889331d3456742d593222b6215dc49915b90a6e10b858c84bb1e7c56940098012142209bcacb15b204c40a58137053508a656c8a2b091211fa01cc0390a962b2a049c2d50126325406d8c8b191a325c31f8c7718f6319c12e8c4b045a3132049c54d057631dc114854d012609746348c4f057213e412c82ab04ca143c1548be115fe2f8a114cc6118ce08a412e40939896024c626417382e62b2a2b5cadb09ae2b6c0a082668ad3027404d81f08acf1ea42d086088acb082c02280e88ac7344438d8d12872b0e540f8455b924a24b4574450f8a1e2fd215dc2bb18fd0f861f08f2e8a9f0f84796454d8576320212cc259184113e627c8c308a8306ec3958acc83db2b4403c820b03d914d656a87ff127a2352299cacf0b3e14c656787750ea1114e232845315cd14be56a83550ffe2372296cd630ef23592295cacf0ee619bc3aa45299cf2245c73d45278e52075c1078525800a080a291cd9f04263672290cd711ae6358c6b28d571666353a28fce29112a38aa28ec92715d1146e3b28ad086672b5c1998b150679146612883ec8a2f05041f545158b3e24f4289c38109d2083a0d6c1ad1599144610987c3159a11a402581a4827f04fc09e8ad10f862b32231c339167e0cca1f3c913121e2ba21b9c37315b90c4656c823d09560f1a186c46302b610c2165c6c10d9207ca109cad304261f3456642c78226046c42d42bd8db21b6c0f942b587ce2b6a133c469095d098e10a853484c31b5436681f284ab20c450e886484872b3c3aa8b750ea108c6336874c845f018c04181f0828f03b458680f2819b0c441868ae6819338a415e8e2a801708c4288822f028e096c65e8243058e0ad4005825504c2098c64e8c8b193e312c13380c9189a323460f85e68193309461c80cd1896322c0648c2c819b311c61a8c4518b631bc0668c82856b0ad462a82cb01b631aa163c2cb01b60b1c6378c850016327a288c4ff19cd08c667d8cf90a2233a41188cea8a23096c65c82f906520b6627f8ce484b70b6428882bb190a096c1638c708a23326c15d8c7f18ee32646468b1f19150aee12d8c6d18d6099c12ec24118a1096e12082b518ad090615d85110a26096c12e850f0481144e12c8c228a2313e4619450f97e201345f9450d9b56001c6d6450b9bca00146f345079be620d46fa45059d520de475344ad9e0e289478443e187c23cac2448f2887c32b641f08f2b095a3ca21f0c3e115b9140e7a382271e910b267a780091ea10b1e15a8c5b059213e41308c36856b0b1c28182590569140e27c8c3489ff336c56986dd19b913f66ec8adb04a6375a0f6c1ed15a113ee33a874c89f330b403d8c2e89ef322c64686570ca2083a27ace231c6e38e47148e2b1c3a2d1470a427b849609ec11544e98ff22192272c93912662ba2271c4ad14b2127a270c7750ee60e0211ac00104e608d226fc557041d08d611a822a89b71d4c56744d58cea1d4a269c831143a2852268cacd0e1212e408e820e899b0b043c483d6898f234c56a44c18e962b3a25ccacd08f2053438442c18f1a1e441c042bf85820afc10144b79ac635943ca8ace896339e473d8315125e2b5214ecacd08f21c240a2814d053912b6256848915b1127624e8adc810b0c040428304895f09441f1449592c2258c0f9448f8dd62b2a244ca79159d121e31c820e87eb20ec41e81f2809b158c0268acc87530fd41fb8202874f0ea41d381f0890b229c458820e89072b5446c8b8911b5120646a8ad488ff264c56c447d925624c4107447b9256249c498820f0e462ba223cc705159911de56c83f7025e0f2a23acadb04920fd4239c3ed164e0f9a238c5970c0911be39a873315d111b62788ad687c33ca479583e114da2b5222bc78315d1114641b885c888b345c695444395a61aec3cf440191ba2b520c1c38d080105fe0bf818310b911061b58ad683532b340d78b270351088e78b82231e3110de1c8849e862b39e418a8e7a88671ebc569442b841e10a63fc88dc883b2c2c076441b86662b5a20cc6bd142910567258e6088271af4522883107f5104675982211d69100e79a8402881f0ccc56b440d8736125a205c76d15a110161c8849887770eec0f94225844a3cfa201c2251e790b8e1718ad4880312ac24f43c5830a0f120a8cacb0f5e054211fc23f0801054636281508803200c56c415195961bac0a886e887ff0cd456b43fd95022ba2171c2e3166e0b921fdcb9f14290fa677683f91ddd0f8679484b31e550f7e4448b65110d0f7642e8b9110b5089679c82251e750f6e4488a2910bd06be0d78acc825704ac0a9820e87b30ccc56b43d7911e)) (q (ReplayFast.packedGroup 6 0x134236bc0a715cd1b561c0820f10122222365c34b07fd1b1e3fd8860822b152c08a854c8d83186c76386b90d7f3b547728ef48d7b3c3c2358f108d73142c28282250a460b6420182c88d6f0fc457346b58eea083a359c14507c51a6e34d8ada8d632b5c2be8b4107fd1a9e3538b8b0d591aae2a286aa8d5f288c42f46ad8ab2291444246ab94461aa642f8b8510c11a9e2ac8a4511051a962cc829a8d471dd42c246a18702083c3fd82548297052c2d1469d9012083a34dc3f108aa0faa33fc7750b621612305c54310be19fc08d8b670c1504762a2885f023a123a29cc53904c51a6656886850ee6164234bc37315b51a5650e86938ffe1a4642e811710c910ae56a836106ba167c215468f86ba083c3fc85788d1b2b543ff8a7709011a262a38a2b10b91a1e49d85470b421ed4302422995b21ffc33a82288d072b54107835d0b3e15e2244ca7b09122b5233fc11b022e181a092c499024a136a29acad514ee14d233ec7a7088519ee04a809703e119e604a80970c8119ae0ee81db0c59198e10281ac82f72b2c0ba8b2102f508ee56a823b061e0b9a315c3810efe18aa330c53d04c5197e0af81f0867f0dac048833e8a7f14fc13143a592f22b741d28ada8ad72b6c0a084d70ad6221c441825308d60f8a259c569096519762ce86370c11196e56c85090ada1fec339820e832715b40c9847e8cb313841c086538ce616222bfc7f50afd0e56124863887272b542cf858b026a15d20dec1bd03860e12106c39307290816102820d15cd192e127822a8307060c56e405780ae015424b464995ba133c24b864783ba076c0f84645836606dc1c24643827604a2320c3a3074207c231cc1b3036e080a259c36b067d11ce2398ada891312242598ad88c63178c14d435986b224f456a462d85020a0c0f8462b87ae1dec1c04629901e15fa313ce851d0e0c547368e4f1cb118967678ee0865b3b0c74f832c8c4739f474745c19caa39ba2dfce551cd116f67178e4285570aac70c45bb9c0a3862286ce051c3d141e28685068b6735a46be456f9ad2360a293cd3d1aa513fe69e8d5889fb13fc695432b99de3422166c2cd1a050bd66778d02855713f415582f50656373a27ec4fd1c0d0aae29382ab0b823652293c50f0b7e35fa287c5030b7a35aa281c5030b763552281c5030b6634fa281c4ff0a1e34b227fc2fb09fe346217dc2cd05f63412166c2e1059a33c226ec721039e149a25dc9510add12b6527897e87c32ab4350437d955619f2143c37d050d0be626e84ba8483090417c4265848231ec132850319250b8612082e1095a31f2111c22307c1142e28583e08c433bac77d461f9dd23bea30eceeb1df1186e7748ef88c333b2476d46179d923b6230ace97066d184e73b8e8a8c2339d474545fb9cee3a222fcce751d11175e7258e628bab389471d45d39c4e38ea2e8ce271c79173e1938e1084df362413745cd9b1609ba2e5cd611ae917266af8d748b8f35846bb45c59a6635222e1cd351a95002e0058d248653002c69142f998f60b82120c2f90482314a17ccc4f18d10b267a082c885b33d047a2409381263432154c0931a15002e049800b1a1d096e1548cf28127170c16c832905f2024c12d8cba8b870aa467b454f855233d2164cf430591089679b822487c33c941f045239e46153a111cf050445142e781822289f33c0427c45059dfe13e219bcea5066d0cc6751833088233a8420885051d5910462088eb8864f375419342ff9ba60bfa17bcdd105ed141e6e682f489fb0cac283850b1b9613f46ed450b8a1637a2283c5071bed09be6cd826e85a7366416942b99b2e0ae2286cd9305550cae2e0832b0a1a36442918da08a1b14346d745c19af616fe6b385bd9aa216ee69d85b39a52143e68a84ff9a020bee1668cec85c3324413242cd8a0613fc17d82e11966323c16644ff89fe337a281cc79095b313c632425997c609621a1cbe104b10b261a182c90a063d32164c2c91ea90d0e1a184ad0a063d2a256c2c91ea5088e1118f15095a3c32111c2231e3913e627c8f13095a3c2a27cc2231e350cde19b85051d610cde2088ebc86630cc42828eae8663104475d432d865a1414755432d88223ada193c327065a13f46f1432d8a1637c2193c5071bfd0bfe17f832709fa3782193c50b1bdd0bfe2838dfc85ef0bdc17f84fd1bbd0bfe2858dec85ef141c6fd42f585ea0bdc27e8ddc85ef142c6f542f58a0e37e2137c26f05ea148c6d442f58a1a36da169c33705a6148c6d342d38a1a36d215cc3310572148c6d242b98a1a36ca155c32d0556148c6d142ab8a1a36c2154c2a9064e024c65b82f6855313fc671426584ca0bfc17a82d31969099627f8ce084b30ae427c825905560994154850e89d319e456744e58ee21dd43bb8773041e139427441878702083c4318187110911ee497847a8a3b39e473d84b10a3914be1a5852e8b532b5c1b584628a332b5c1a3833886e32b6c264851884f70dc419c408d800209ea02ec217011a01cc02e443795ba12ac21b4077842e01dc02e44718bba11c2138c2711595169e10987d086ff0dfc56e4307860a2cf418345a586122c3418145a3959e1d545b5875282ab08741fb8139036604bc0aa449b89362b7220ec41d01e1022e10d808a8b271c245664497892e2b7224fc49f15b90f8e1f18ada8b231dac568458d8ece) (q (ReplayFast.packedGroup 6 0x7c2411c82315b120fe29b82628d131ffc344482f81de2c0407847698c2a185a27ec08f02b21da217dc2fb09fa11143998cfc81e703bc58180f28fa33a04208c7d11d221042416c9ef1ddd1d0638b874082d705ac107482b991a04146454829890e18d2268ce7109a20cc2413c3e915b5188e7148b451c550cb6311832c904b13c456b458d8b0a2ddc2c6448989122b3a411c675143e11fa410cad11a9a14b440fcd571ad91e4656585470f21207628286bf8f9a1afa043c3e3010e0faa40dcacf0f6a14aa288c13f0a2114866b985211a9a355a40cc39d0c9519de29d826283ab358c3c78d6483a307440ea8ae6826304c433b8aca902f3a1440acef51d263b9419888138f9a3b52408c2510b49203603c87f090172b6c22e83e2900f2b6c22e83ea880f101c56d480581d22c4c07548038f4e1262400c2530b491fc61828b3906051fbe03c83048083010420e47ed8f52168430247eb8142000c10147e980060c7c10147e7827a0f8a0d5cacd03562c040d647e5841606923f1cacb026205da274c07901d50f4609783f707a104c609884e915b11f863ef8027010a080a348c51f1c65065e4328691032e083a3efc0f700de03ba3eec94306791f6e6888d13039e075c10147d986ea1f5603c8300890f18dc2434797828a0ad23c4c0fb01fa2b9a04cc09904051d965658675143e152a202cadd0956101229fc5e50d86157429f46c1843a083a35cc22d04b9178612e85e08c4324dc4a08ae88aef2b543b2857686870d0c77386210f2e1ae235ec5db04b909ae1a187890d7a38e47248e330d81096e1358cff159a2b2c675873304b6341c68d458186861e2435e85808ddb0d0c37647d386861ae230ac7890c290cb635e8789065910463c484108a9f09ac2a745078d6e141a17bc6b705ed0bfe35b82fe8b9f1adc2e742a984d60aa2155c26b04b5024e135809284b3096413586b70555140e13582590a050b3612c826b0599143e12c826b0a1e35f227ec26b04b213f217dc26b04b20bea170c26b04b20b8206dc26b04b2036a2e2c00b0b89170e00585c28a170d0c28542238686088a27cc34309f114161a185048c331af430c46178d7a185a198c78906610cde3c48e99066d1f4635e8ec48f9b1af476347cb8bba177c0f9423f900208fc56a425f8bba177c12f47c183e21ef612783008f6f148469b8d408f1f1e4c3c7820e8f67094418047b1959e1eb63ba824284a7094c56d45758aee2e142ba47a388ba04f40d2479f812203ba171cad5070a0b8a190c31906422b9a3cec27304ee07c219ccad706960ce2231c46315ad18fe646863f19151ce656a8e51062a1ce23cccad109ae05040f747979dee3b7c77147918f6a152a3c6c25904d60bec22284fd0ac633fa3c5c82f106607ca3c3cad7067a1ac413c867a8ebb13c456e8aa915a50cd62048ada86532b5c13a834f0669002e13583290eba33f4375878700151d76154800a8dd71ccc67446bd9d7e0e94760426b995e1af46578cb10dd609ac56746eb82622b2a35ecad909d232c21a1cadb1e221af43ae425984b215241a146b78d6e1bac56a47899d3a3a6c4a1478784b6024a347c68f15a91e162b18cea8f072b6c128845b07c51e0656a859f1262131a133c26715b51dfe56e84c9030502864fc89f7041d027e050809f06091dee44986ac8edf221425c8380861f092418785a48edb09441b383088cff19fc568476b950e2a4424f4769806200ba365c6cb15ad1a8e56c820f0cb61fec0ce88648c7b095c2d082e48b5b2b442d686a28c7718ec31e8ae88ecf229450c88648ecb2da420047638eb62d9c329476195b22b3c06b80dd0ce6196c0b684da8ebf1174218475d948a2b32329cacf0ee6194a3adcacf0ee619cc26d43cd959628ac33a83cc8eb308dc1154755948a158443f475390be062c42e41538932054c2c5422b849a08aa3a8ca1d15b1045e08d81170c051d3e1d483c08e9b2b5c13e874b86ce0cca363c3810d8e083a3a3c3e307d6092403582028e8b2b343898685051d1b9e1c086e68d83391c2c0ce5f1ce21b02250c381041e1fec43242b7856e080a138c4cb094101a656587130cde09c45b0858080bf01a402f47418e26083a174c2eb05d211ca39fcee31de1071e68881c71a251cee56787750b3e090239cce5904cb39b47404241959e16245b9858a81b7090406d8264805b00b416f47379c12387239aceed13f23bba399cd110376344a398ce79064a39ea38dc8930d4d1c5626b825106022d24185471195b60ad459d83ea8e1f3b44771470d80f203a2385cd110e52344a384cd391a81160e5668ad10d0a160c0b4840a8e0f2b3456886850b2205a42c146ab91261aaa382c36b0e0703c4042835688fb39e423e8e7a8dff1004093848088d711ac56646fd84fe09e40f846f58dea2b2c21d8ad90ffe28b434846fb930a126237cc8831716221237bc55711051bd62a28a310d511bc633481f28827288c20946ef9a221c8468946ed95b63b7c1f4861b1dca3bd435c46eb9b8e08fc6e446b79b8e20046e443f387e61ada374cd630f1e3592360c6130c4e1854749861706621b02370c7710dc11b963728ada8dcf083c28987f916c2218a214c92b085109563ff82548dcb093c239415d82ba136a371c49509a51b863bb8ae88dbb39c4742405f80be15ca268ce851d25044606c80d50222) (ReplayFast.packedGroup 6 0x2ee5688425084e2b5c1b580bb07b1081e116844107b105f6509825c817b252c2ab86d4811b02345688acf0846108456b87a9082e1094213836b07b202ee05d87c3159a1d7c56d40bb94261ae2019c2430065027e56e84a3097e127a046cadd0842105c21284270846133c56787a90b4224e404f89390846108420b8425061a2b34368808d15ad027e56b8405127e12240a984990262284449d85750726063c1c0820f0006150c1b5887900f20214182892f04a60c9419f86ad040602f405d8acd036605f2046c45f15ba133c56787a911e2221c046893f03b60a9c35e8649094e128c04e807909660a5c04f820715cd24e656785a10f52253449d8831127125362118421084a2b5c1b3808d0c920274207418b8956133208bc11706ba083c0c58578899b0f3c1e9849e870713341c183d69163150c45886f892732b74211840512722b6a49fcadd093e2cc415d493995ba1084211845d09962b3424f871b09120d82497c605045a0f62490c5db090e183a48fc36d07b10d860a98360923b0ffc58c833c9237063c09546b58ee61ad2443cadd099e21e2094c12d025100ce2c585a30912221a017c033005d1e5e3cb8478923304c424c46d78ad20f621e3c36b081d0cd61e586d7078e02d41e540a1866a086c05046018c02217248bc4d7101515465668561148a164a29cc5510a7124362b782b892172b2c01b8acb025a11240b946238c463852484cadb1e62136479945c39a4e34c42e145219aba1482483cacf111a224c1c087438b3606fe482860c837b06f40df80cc8c1b18245af860c82bb05b40ae42c78ef207f4568411b858e046c5c988628de32b5c41a822d06d60f62095c7430ace1814089812a8a7714ec3784905893204ac2c54643825a190a481cad50ff2235a3dbcad11a9e356c3db490195ba12ac15d48f195ba133c31fcadd0c7e125a477c02b0405239656b834f11c9197e4098ee48833288c20c416182c2197a476c5b30a0d23ae46e856315961f6c41582fa91d3358c0fd8d6491cf2b5c19d8b430af9239656b836d01220cea471c4cf03d923864a1833c85c30b8446ecc4b045a313246dcd431aae1faa445c5611296222a46cc7231c41235e56a893b0b42131a202c4ab07221014598849e91ab2b5c1a588d3812215f2468c837107207ca467cad9143a142231fcb4f09390b8617080db0c7e31da3f3cadb0c8209443f348cd8db215c2434c06f10d11b0618f892b0d811f5626b87d48fb3094426b87d891970c4c0378306918f0ae46b68d80857f38a415f8e2a90d30c941834797808e0ea43cb47b98e72104235bc385061e0c14037820285a714c43dc404f85be013c17342b98d6e0ae2137c6b70b8e35741378d710b9e36142ea82d3082a1c8c2fc8e210ed238dc30d8e4910d21f4a283c6b70a0d22fe35b82d28b9b1adc2e648b98d6e09ba12cc6b704b1120656a8a6b09011b0636082029163162c24c8603020204aa181c30506060de41298888805f0274022802e915f1294254886a915b2b6c128837100ca0f8a023c309008e0c02332c9630cc91c266b885210a5a1c22455c8251552127a203cacf09c2168a0cbc3810a2615143544127824e233c4668196866b101c19a82028f1f1e3c567470795a2160c5b6870691532b443e181f30d16102a453cacd0ac21f2425c48a19c52228471547eb9ade34dc29342b79d963b420b5c3350fd5045608a816b0a9903267148e2b01920ada443c3c7026304c4567488181b2037c34747178ab21c5c2c947eb880e1faa43fc06507d915de56a89110aed202e56d8141101521f643a85e481e701b407944859c521214715411182221a9a43dcaa915a521e603c836b0601195632a85430c051ade6c787a31b19024e35b809310ee341a049c0931a3d21de6888d1319fe2cbc67e487588d62b6a439c5df0cc121c65678a6b0b4204c43d4849890df13bc365486d95522b4a3b2cacb0f4e1d922f2cadb09960e1a2f1c5e30bca07ca435c1b9036a2b9a2cbc59705350f96574877714e2162a013c36b004d099e56d826708d209445a683e490d3397477a8e711dca216e742884f10252156675832b1596346c68e8733109733f417a47cd95ae0db437e841a8f73054c10745cb9d023a0c2948e650b7d15de3fe8576837f06fc0e283848b8f172c2e38d631aca356c6a78b331a99048e30381230c0919664128adc8c3329dc56746178cb22b3a30ac6150c310cde19b861885ef0cdc30b42b985720bda154c2a91a3d1ade0498d208c331f3430c43278f9a3b5a17fc2ff0d6e0c9c709472785fe383a391c2ff1c190cc674a83308a3b0c5456a847d0e4e1c8c28e446b949a11aa3d1cacf0f711d1e3a38ada84c312541304763802a212a1c9c393159d1d6613c87588ea324ec42a45878b0e2b3a35ecad30f921af211cc1630f4508de3b18ace846708cc11c82370ea2219233ec67d15a518c62cc86308a2f2b6c2658516896b122425a44fd808a13f215fc89b057e228436045758aea2b5211ac38f049e08d2195c54f06551d4e511875290b31ffc50e885c873f0e741cf81f090ab168442a48578a86218a42ac7ff14ee237a429c669093121461cd8ada909f3a4c198484d8ac211e2130c1f304c21a2c332484b8c8208aa423cacf04aa29dc32c4843959614ec3b246658cda15c22c3c6650ee6161a420c3970732)))) (q (q (ReplayFast.packedGroup 6 0x1e8e116867b04ba016c3d148e386ae20ba3e0c4c910f2093c1b5807911c6076c0ee85690aca1f024c3c98d130e07b24c0c8130a9121261f9884881fb0e344d4406781fa2b641c685d700cd11de704899688a726846b6438387061bb219dcad7068e0cea18ec84f08220cdc15b43179a22344c3ed81d3062e0c74229429595b211241a7803704da11dc15882948dff2b342b086ed0dfe1dba29ac5350af921262eb83ce901b02ec5a38750821732340858c8a8fc701ec18147e186ea25d21e7c3cf15b105d60ba87e313010f3e1e78b210791089e03c8631009a089a321c7bf13550cd62cf89310ae90a9e37e874a844f0c043f08253043a0e044424201888e129c1a98201044d04be224834f0f3a0a5205bcad901f603f44cc8356810b0d9c2678ad9012201e443c880d010a0a9c20e80fb01fa0d5c0978335014a1e242eb80b70791025e04b86428dff211442486fe821f1fe44468862821b043408749af8a3e38ca4d6c7a913572e0c12e49a995522b724d3c08103e125a671b85b3014e141c22f8968934b147c4ae43e587ca2b3a4d1c6b50caa1b8231dc63b0c1926862968d4e9337266c28346438cf62104321490b82ae190a3f5c36b0fdd08be56e88f10c92077411746e980f2082c40241fd9a9e33ac5658d6d0fd61ba427b82fa83f7358c6b281d503fa07ec29248d386d6234a3d1c7a312150c9e1938ee4933f08b41b584628533013414c489d9c522274715499d908224024afc50712be266e4b685b293031e8c24c434398c233ac4c08403000a0d0a25ece291c56228425e45978b2e18124ccc12f066925de6758acb159a33fc39989768d231a4410349979c3a25e2191c36b12e90c6e73c8e7b06360c8c573495b9c2a147c4ad499587aa0f4c1fb809893272b5c2b483c693233a1472c884f1cda0cdc3e882b6931f361445f47bd89921ef40f8498b9a3602aa4c4c79d0c9526066308ceb1596100c17d86ef09ed25fe26e8d1292f338cc103497785ea100a3a5c74b15ad242672c8e6c83a339e473d890906460c6c0e8497580ea0c0246ec93b11b907b65c18a14827704ec0f6497386d615a423149719c6e17e44acc0a70ed2397430d8e7112b125be2018d4292db100c293496b9d0239e473d87310d8125a61358e0b1c391b0649886c092cf149c47649659c66081c72c48cf8ffe233a4afcd111a261f6c10d872092bb39946ad87091b0a22fc3918d571ada174c7108d811c6e0ae40538e0908be256e70e826a92b3205c28743099b020ae204cc309008e0262087c10f15cd17163d485c492af026c03a80e891bb0e0446e49558a86217a4a9c3a512a3134c56c494f86ba1b54107838117161fe42804745959a1f0c3a240a19dda0284777494d95ae024419447178e2e2b3249cc5590b251a3672d8e6d0b961a3474047d38b1616243d187d2925f0824076464383b6190a160c2c10705246633785a28a5f107429788048c6301e4402452f81861e22058ca7514e22ba2057c0b1015e05d2093c34f143a29dc29a852f0b32234409345b58b6a18c23fbcad90ffe287453b847e8d9b16ec2814423922a15d2046c4250846023411683c68c53101456e44fb959e29dc27d42c79ac60b1c6b2457191d6180a18ccaa915a5022e03781030632022a219c68b0ae102360468acb086618a2332c3cf0796122448c462995ae1094211862912862472314c42508462b3c2d0808d15ae2b2c2a3860506d60cca304c7ff098d16de33a849885af0b5c49f408d811a2b5a2cbc1130c1114262d0823194ee08c2213c6cd0d16199220bc3f5082d10862db8596811b02342128423078d105e3fb89610c51067e3fb86288177168405d408d811a2aa4569417d95522b4a046c08d02fa108420b8425084e108c566875f15b505f656c8acf14ee16841168421082e10942118ad30f522814506817d006612643e18091123a2b444a1893f02560b5c3fe84c7033e1422484c73104060c7e73c831f1cf51fa649d838104a91ca673c8e7b0e621fa423e47218e421ca4107483f8aa60af441f81f291d7040408c859291bb1aa42a185129133251c441425984b2140a443ce79063639ea3e9c13102f102360468ad28f1b1dd43b9868e8ddb22145b188888abb157433044bd9136083a251cadd094612f424f468d862a393a291c7750ee61b8444c820e864b148c19245d78946129c57343c7878e2b5a046caa9011917162d08687061a05ca1a1cd2711d50ade484832706861bb415b42fb9a4e237417d426f9c7e242413745bd92120d0a135ce3f121209aa2c0cd2711ba1e322abc9090b01152648486ec8a1f24243e945039c7e16f222fce3f0bad105671f841484b323746938258888b23746938502859b2374166444191ba349c28740db91ba036a201cd2708890cfe69385c48017349c0058d331a9508964848224864b242420142079c7e391a05ccd271a6102ae6938d2e814f38fc724408d882e10942138423011a02ac56787a90b42029c53b8499026219d40bb81790172081c186c93b0a92181205dc93b0d19029e0538421082e0f2c56787a90b4204c42108417014e0f3c2448498811b105c2108acf08461ea405d8add011a10842118425080a24fc2448ad7061a08b41b583d8861b2b3c3d4842108462b5c2d08499099e105c019842512760dac03c83330256240c5cb892b0609) (ReplayFast.packedGroup 6 0xe3c3ac422f87822b6a103c8330a7d081611c8acc83931a3439c414f95ae1d2c13f814e83471e244978ae683431f0c4d5404181f201020a7c279045d052e0a7814a805f09dc017418984622b3a0c0c1db03ba1e720bdc15902ae07c20bcc4410a0d05c613688e4805f056401741379af20c22097c8d315ad03fe22988da81fb2b6450e87ff08fd030e24483ce816f210449f409786ba1d42042c40309fd00f607f8146800f2b4c00389a880630994198400795a62aa467582ab0126170c05c8d371a8a171c0038c7701b621540558d410a42173456b836b01fa02441678ecd15b22b6c569825f09922b3c565808508aa11a42338e150a3e2094100809f03061e24727882f00f22b446a688210a5a361c45f82ff0baa105401889770a4e15bc15c87271c4213240c18e4f08d2147c71b80a71cba39947388613159e02441b5820108aa119c12f809f0f1220bc03c8ad10a5a38547908efd1d1a118c6bc87691c0216cc70485071c3a16ec4d78503040e1a3401e40859e422b5c003836b01fa02441678ad915b62b4c12f84c9159e2b2c43a8acd0da220944188201013e127c0c18489012e2b2c56b80fd059e2b644128201000e31dc06d8ceb19fa0bd456982ab0126170c05c8d371a8a171c42a80ab1a8214842e6836b15b60fa4766825f09922b3c7328efd04a211943b68085008e2b446a688211af20a5418b852d1b0e36047008403117e0ae42e787231c12149c27a8e230b66029c2e8850708be14344d782071dbe3a342ab4097812e21e403c825304920c1c19a82270426030c3b7804d083a14bc05280b6812f34dc63b80db10aa02ac5678ceb0556024c2e180b91a8a171c6a085210b9a20846c388bf05fe2b442968d4d1dbe147c70a836b01222b641f48ecd1dfa3a342318e011af2257201ec627066210444098ed10b7900c60d181a1028d001e5698aa915ae04dc56580fd000e35e456d8ad304be0b3c56c890b08d23a3428f8e1508ce2c9c22a8825040220c41f48ecd099233ac1558093017234dc6a28acf1cca170c43a8efd1e42027c0c184971c9e077476f8475007a125c0ee849f1596066c0c480390dca0ad4324809704a600c43aa817b06f207fc2be83450bad00f612d80ab1a8221e4129824f0dda1924449888d112a00c40ac81d5025e38041378e791cf61cc444386c10c72081401e81ae80732b2c1d883b7006f05e457d8176800f2b4c5548acf15b62b4c56b80fd104a0e4c09b846915a21f1428f8e1508ce1154167825f1a6e3bf40b88acf0b422b6c09b84690ac206240cd8825059e2b6456b84c90306393c56980fd04be127c244809f1e422b4428f8e1508ce11545658201106234dc5678e6510ea3bf45518aa7000e2b3c5128a190fa61b842708898800f35e424084b1110e2b9c00381ff07ae05ec01b803882e3052467582ab0126170c05c8d450b8e35346ad8ad10a5a35c42e68d411042361c45f82ff15b213240c18e4f092e127c04f8f211d1a2b2c10083e91d9a399476f84751af212044ae8e790e62221c700863915ce08d4224834f006e1e8c0ff857d02e20edc174414984b602aa01cc0390d5104de1c98ad701fa0b3c4128adb15a62b3c2d0825f10ea2aa41e58acd0f9220c456c84c9159e127c0c18497091215d40ee81db026e132424f848915b2060c2ba8497159e07ac24588a706762a8c5538533066a24b43d083d7060504de15388a70ac211e45518aa708f607b40a4829d0d3e0f841be897d026e25ec2c4818103920e0a23dcacd0aa2286437f847b1001122e1b38714879713245548acd0f922b6469b8acf1cca3bf4790849f0306122472785750796385428f88a70aa22a8c553851d1af212067468ceb0556024c2e180b91a8a171c568852d1a9a356c6b885cd1d9a2b646c288bf05fe175420a85f90ed21524409884f1d0a39c472e80a71c6e38843918e01069e234a1eac85501550f2e566825106ce1db41808335125601ec2c1820f000615543cb439397062b4a188ce35040d0b3e50e8adb15a62aa407e8ad704be1324567887501220dac41881ed104a127c24b831100f2076c0ee83070f7a0b3c10a84950b3214d2188c87515a20c420b6c16d159d0cee1c086ed0606094c16783010aea0de449584df110505b633982d502da1622188c7ff143a2b3c53b84c90b421ea449d880d046e14c43b6883107020c0c0f6886700f614f42fa86a50929097e43a83a5071a2b6450e883103d903f656989a906222b5c5678adb15a6181456c80fd0f522b2c12f84c915b224ec56785a110f20f5441883cf0cca12242558a2502a60e4c46e425f95ae2b6c2648acf15a6181456c80fd12761ea42d08acb10ea2b441b587e314d621c424c858b06760f3c1e5848b09562894240891b0fe61774378825f057a28523f1cad315b62b5c3028ad9159e03f42648ad1062224ec3d485a115462a9c3ae88ab0306122424c858b031e0b4c48d82691346150c3788a1910bd0cee1ea89950b4a000c16987f91256237a188cadb15a62b5c3028acf15b203f4565844909921ea42d0866500660f543f18ad907aa112411a84c901fa24ec2d0836b12ea16944ca80030d6a1fe44958579062204b42b4879d06751f8e43c8ad08c0b24ec56787a90b4221d45548a77101a287456e84c90eda20c40f6896312c21f2c302853d092a054c48387e30d49)) (q (ReplayFast.packedGroup 6 0x4460888acd15a22b4c3e18acf0b520722235c7cb060d0c7e37e899282232b34569811105462b3c56887c3083a07261168306822320c45698acd0da22b443e1846b02222b3c0e488b3116e13620e4c51f1c2a38046bc8ceb055633f46838ad3159a02343688acf0c4a0bd40558ad11a9a024c69b8d451ab61c244c787231c4238dc6a088210612382470e89790732002c29685c905b21754053846b0aaa108c77e84851e42044473284c91ce2127c309862709123a3442783370a36147c5678d370156350441083091c1238744bc8e6515a2353467582ab012635146ad8709131e1c8c7108e37073239c4313800b0a5a172416c85d5014e184c746884f066e2b5c77e8acb0b5a072415b812f069610447278909063d146e56c8ecd1026152226cc70709b223ec5b688f50e620f0c3ba87c089b32b3456884d90cfe23cc47b876f0a36157c34583488b5b399469b8acf15a21bbc329898b118223246a08e7b1c9e208418485b288470e94211436395ae0d141b1857c8ae3240c3f144858222298c2aa40c98192086c242455595ba2aa456943dd927614f41ee45038c7e254c24b4423871a254218fc31f1d02038406c847c87a724ac48143618612073e6a08820839338744bc8e6515a214b46a68ceb0556024c69b8d451ab635c44c787231c4238dc1cc8e710c4e002c2e482d90baa029c308884f066e0adc20881c90a0616ec1fd8403039e1c2c727847d0aa9044656d8acd15a22b4c3e186d1084611ac3838acf15a62b442118421159615c456e816d12762b3436887c315ae20941e7846b0f5204442d0830705720f4c2ef878d0d061a3c3f983608ae32aa45694551906223721accecd15b217ec739835887a7150c2b843cf95b20e34255818307a60f3a0c5cad9071a062a115c27904550d663b4835889b31a143a8445386d602444734423811a001a1fdcd4d0aa22b420e7cad11596100c1a18d111a2631dc1b588cb039e075c26e87cf0d6e13642d6431f9d02172c18f84530a05044608888250546024420e4111959e02340888a25159a1b4443a8acb02da2b6422488311d1a0fec003851f1c2a393c7008ceb19fa14a477e8ecd104a3534155809300162b4429685c91e42341c6bc862505b20bd42ea80ab082a351c6ad8d71131e1c8c7108e37055217ec3b485491026213c7428e731cb225e469b8e1d1a821b02088c11115ad0d862d888a882230444569435990b61522088c8310122044441283c682230234003887502da2b6c1518acd15a21f0c3688111159e1e5c412835915b20e3409784cd069610aa1acc82506b204ba0c7c06f01e1045e56784230b4224ec0c787a90dfe0d8408b88b08fc72b3c3d482d3112622c22c2cad10b721f1437684e10b091f4e30d8e590a1e39cc40b47c18abe22a2312c62515a51bfe37f8ace8f4716843d480328f431224535893e8f2f2b443e18684899b122453584cc85ab19cc16a476391261be407388628eb307cc33684da82db02340b647578abe21ca38fc36b0e3d1d4633f87308847167c211473d9c6e3b2c4ac47398e4e388202ec1dd00b91bfe2d087a902a51a1656886850ee61bfa398c3810daa156437c440b96da102a390c59d122a237a38fc4cf0fdd04ee56884cf03b604ea38ec6b50b451a962d087a9093103fe27f80fe86ff076c1bf461983ba0dfa164c6b50ead089611282c885af2b4c3e1825c82db20940038adb10ea28745698aa90d4a2b44265883103da0e9430c8acf0e3a0b5c0c1837303b6077456b82390f3a1ffc50e893b0b421d4434a816d06b91c7656780ba8e2b23ac10746a5904a001c50e8ad315ae20c443a81ed12c2258c352871506960c5a38acacf01751bfe2058b6d0d311b0670486bd90420c22352c4210f9607cc3468ace8d3f1c7438f8ae88d1b24ec29e87ec8d03167c2d8857a8ccf2d4415d4509959e1ea4284419f92c2067a312c0db18ee18163d486bc8223044456645d981b60bd22e7ce210b9b38dc15445c3868e08e22b9c0730ae516be6888d130dde1f6c63b84dd000a15844a585af0bb61f2441445b39c1215567108e37014e17e42aa456f8d6a16222aec9630cce1a0446645578992125a2aace1d055225e473889908aa32b3c69b852d12cd14fe76586248a6b3804240452f90922b62283ce731d0913d637c80e70d51137e03c882e891715a42b241d39a22074c68944818a1a147c4bc447f95a200bc0f8835b83ba0d6a033c0f701f603e4033447b96d615e220bc6d9082e0af21adcad104160d6a210c5dd0841117e4bf8d1088a7257c2dd416b9dda05ac77744419a221c84689441d95ae0d9c20744058bbe031441f43e18026003c3f343cb906617642ae42ff8b9a0bfa1e0c8b905fd0ede2e685ce85b322e42e74225844a0b62053c0a708bd0e660538e5e8553029c72e40b9855202e2049c09301710e4e6c388be81573474055438f89b22b6a08bc11715a904ae39e812a8707267456e437d92e62b5a19dc7c115a10a9e1538ad6866b08b448f424184821f4a181c7f106050cc619a8ad4862f234c56b4307935a2b4a0cfc8b3033d0ba648b8ada859f101456e42b981c2220215ac86f15ad0a760088762852b0e2c0ad843b0ebd0a1641a828484cb0e944bd417182e22b5a12fc39912150806273820084b726ac56940bb81762b5211cc91d15ad046e089811a8463) (q (ReplayFast.packedGroup 6 0x88c19281110449071e2d5829a81fb0e941c680fc8383344468987db1596158c56681c70381041e17e8ad681db0ea41f9803f0412041c07643bd828a094c1f14393850a14fc77943598dc2229413442478752091c1f643559276151c30143518a8e123a1a2c94304710c8620a85f88607084400442fd8cf60ffa17cc59909f50b263dd83e68323244c0c8429392761a220b4cacf0cde15340b485a2851b19bc38e42878b4213ea08ac1150ad9085e56d8141100d07060e082028323243c1ae8545042d010e10182b100860aba0c6cad103ba06340c88350850b2b6c76f83e90e7d09ae2bc874908010596215835d08f5047e0b2811e84cb1bac4c5421f95b61324456414382862b5a10bc46f091d07fe4168eec83171314573418595b613243c141759a82207c1844173899e0ef20b6cadb09920f82079c0f701e5058e56d813907ee1c420a1c36d0dad047e0b181f0822f012c1b68895055d03fe69b8d4101fe2b3a088c82515522b72052c6a5159d027e6b68392811b24ec3004067931207c2003c067104a001a033cad315522b72003c8310222001c2348ada800f02340338ad3000e027c0528ad910ea28940f688b7092a2b444598b9702e5029656580670892001c04f88b710ea02345128ad303da2b44567811f10ea04445698067014a001c04f8acb088e2b3c0468a2515b6119c45a81ed074a128c08b411f87f224ec3d485a1078a101c24c88c310c9045e56b88fd11f20d641e1804d01220dac1b181a281f71b4431240bf8e46173a04fc08d15b61adc264887515a6019c5128007159605b4088846703da0e9405280bf15b22b5c1b584c9088e28940f683a5062e02441a2852f01f60824554849f076211cc12982fd0f3e03d44a5809e817f2aa41e7849f0912045a04fc04d0785001e088800708d22b6a003c83100ce21d456986b7011a001c5318a2503da0e9456d84c9093e02fc56780a502222b5c04f83bf023e0a341498238823f112c227844d050e0be41b5814309120614568811f0ca6062c56b8489159e2b4418b835504aa13840ba418b8d82037c2a84143892a08541fc88d5066612d414280b50dc9027e43a8ad3011a019c512800703da061435b8a63074a2b6c264849f017e122456780a51596044404f8acb00ce2b64224887515a61adc046800714c628940f683a515b6132424f8489159e2b4408f81750ee61dd42a8409f917622f4256818b15ae2b6404f83a50992127c2448acf08ce061456880910f120d8c297886b03fe082410f877904ca050c2c485a083170fe428d4175959e162c3d441139c4209aa05ec0d70ce60b22038ca1d106207b2033c11300ce02f45698acf0a1201c445983490f961a320b9cacf0f52168453b858b0ee214cc37f850907ea10141078aa715461ff44048485111214044a2812b93d60f92060c8690c7101c643a8ad3011a02f40898067159e168456887a914ee126409885330b162b5c35b811115962874531893b108e20c41fc861703da2b6c4cf83a5092a115423384c902560c3410b849f000a0c8456582730f3a062c0b9817500e2030418186388643192c0c585c502ea01c4060863906070c840378302822720c4088811308d22b6a0c5c15712e5044e5678adb15a22b4c35b808d017a019c531818b1a9a3bf47908e8d0226147c70a8acb02221ccc6758c6105c20cac4c582ab0126351c6ad87090016171c70083b70a5a3b7c69b8d411d9a2b641f48d7912b909ae73285ac82272b3c43a8ad30d6e023405e8a631e42385428f80671276044c56581110e6633ac0338c6105c20cac4c58ad11a9a0aac0498d471ab61c2400585c71a6e3504410839305fe1754569852d1d1a3b3456c80bd011a3bf436886d90db625dc1a485271cca24343938d791c420fec71b8e0b014e387476f882704d5044e56581110e6633ac63082e10656262c5688d4d0556024c6a38d5b0e12002c2e38d371a8220841c982ff0baa1ea456b802f1d1a3b3456c8efd133e16a42b387ed1af20b5c04d8113061225dc420872707f61d447108e0b1dbe1dcc3ba8e371c3a209c053826b1cca23e436a418b972e2b6c2d0893b15b221d41c6818b099a15c21fcc5df0d1904862ed830680cf21d4569808d00ce2b5c4188ad1012204bc2d483550d2a095450e888d03da0e9456786b50ea1039609080e50929027e1c6809e86b323f447f858482e72b2c0ab805702e5019e0888adb15a21adc5678acb15a62b641c68467017a2b5c048836304021154297820914c6128c43581ff00ce087c3bc8750817b02340888adb08d220c428f8e8d15ae2b4435b8acb02da2b3c2968d4d19d60aac0498d371a8a356c6b8800b0b9221d45698ad9071a385400385291dfa1ccc49d87510f5216843b9877509c2199437c83f9017a253c63b86a70a86040406d89770c1e0cac293898b11b60e4c48682ff0e4e17547108e37014e2aa4790818b1c9e0aa41ac8e5912f23874704899f1c011d463d18ace8d832b3c28487a90b4224ec3e5858b02561262303c5430c0d1ade56e8aa915a515566a085548d0b2e5c46b46839c6e029a2d9c8ed0a5a2b3a2d6ce010a3e382471b80a712b5155670a8d4d15a238044d245498ffe2172291c7ff10cd04460888ada8a370f1435244d99c2a147c36641118aaa20940884485959e29dc2d087a905a6090c0e4c8970a45) (ReplayFast.packedGroup 6 0x1f023eac46d15ae02441e347c185a60f9449189028c571f0c36887a90bd2097222bc3d501fe25dc5698acf0da2163a0f4c891111e07a422b862a8f47003c00b8136830f0f540c38d79039e0c222f5c281050604da2f4c5df0bba0982200c8310da9061e1ea80ff15961ccc201897715a612446758acf1a6e35e46a0830903c61b443d4858f18ee2b5c0c383d515a603fc4bb8ad71af20c2469b8d4103c6082c04886810da22b3c2c780ef016620942be418798c216046468c8b1056042c32886570db605d43e1830708da17a42f585e70d720dac5678307041603a43d1804d0096191c000840108c611ac41a8587030d1ebe3e1842708d51a061b58ad689231a042488ad1159e132c43a806315961ebc5698acf0da218923d7cacd029205041058175058e0b52340c3d501fe29144bb449195a629140a480ff12ee036c63b85db0f8a0c1c56741078eb602361c089550941018e03184910f5e1a04566814901fe2b4c4bb82e118c2041c04644fd959a05043f2408d9596036c1708c6109fa20d463b85db008a124404680b3025d0236046838d15b50236248808f15ae0dac19c8ad515b228743ff808d04b61df410987c08f9f1c8c2ea8e21082a25c23e0cad100f203d2083c011001a041a340cad315b60e6c1c68ad90f5e00442488063074a28743408a4503d91a0641a899282eb353c69b8d7902e90efe1df88930a861a023d7c0fb07422b6a07dc137159e2b4c1ea80fb02911e4656b862d066504de3c881368f4731dc2b280db10951e4632381ce8f1b341c4c54789943a29140f6410795ae1e741a7810683d735e44c741e383d6078c6a78d63103d03fe07f8d79061100a6014874703591e0e43a845d159a1aec2c9445388a62b5a221cad30f92110a1a6cadd09de191c1a647538a8e1d4a3becad30f8a096a0b6cadb08d205b23b7cd5b1ae10d4651183508adf2b3c3fd89850add1d5e70a851f132d1cae6888d130e4a1cac5744751959e1ea42ca867309311b6652286d8826704cc0d7460f8b42183a243c4870dad10362068adc8e9f2b7426484968e931ebc56786750b2a126239fc34d15b91b5e3d486d68e43067429f46f78dee2b3238ec1f30e2b1fd429f454b8a962b2a388caa915b91c263d4820c8df72b340258acd027a1bde23481a48dcb2b7426584968dc319d437946db91d214940ea43b392760eca36cc84d15991b5e2cd860c87971b6c1e546cf86ce1f722a5c5470a951b0656d864b076a1b9235bc853159d1a9e29e885885f32b3c3d382f88d4b229c38a468d83e61e2c2c844dd9a2634446b18d65058e1e4c26e46898f8a2b4a340cb8710bd116e56d845b07360dc214bc7c904261f0c14b8ad0870f291456d8acd049e0e1a206c4c9081919a65548ad2879b1a1c3da85a116de0d520f7cacb0a8e0f32035c6b506ba1a04107405180d623ba01dc03b00a207ba0e7cacf1a6e073a333cad10d161f0c35a840a8ccb2aa4569465393061bea187c4c9061d025e1a480968c6f28d452186e08c330a0c27e46178912297424f4613841e001431c46058ef2095c121420d959e166c3d8412983e20834094460191261bda2e7cadb07161d3a0c9cad90cea287c0c9450f8aa6098a266ce591ce6184c3b4861b099a143a2e2c4110b6f0c5474045b58a7e166c1c0419f9076067a2d6cadd0cce1272185c25106ea0c2a2d5c93b0a8e28ac29145a98f86110a2d2c5950c1914fe29f8864897f2b7427782ce831712fc0c545a382b61d7a2c0c58105f62b2a2cec5db0b3a24ec31b85470f5e183a05cc0b91a22024c1558ceb19d22cb4689419183222b2a093c12715a905960b28ad481b3035c06c416982d22b2a08ec11d159511ae2358ad282e705cc56e40bd81c202f22a6c71d159d10164b98ad68787032c20240d381a61532062c0c507850bf61c68ada83d307a417e44238736108a2c8c6cf0ead163e3028ad28b1b186456e437f86fe2b722abc55715b916162e18ad688431634568440b95a2102c2c8422b874208aa13dc8b70841070645b85b48107250c13d401f95ae13bc13a85c28037006c00c81c0803b007c00e81c08103020404183e28ae32b647668980870f21d456d84d7070d009e10580268acf2b6c26b8474804f01e401341c78b1e071a271c38f09c50bce3a0828e82a32b2c511854702a10bc617882f303dd153656582cb144615322afcacf14d208da298c531159d153633487908a8b0e0441889550d4114fe5af88608a63166c29843c390720af443943578abe29141e1412182422b4a172c23f05c900a60d68029034907e61ab81f90f11146e59481a689f7018402e44d982222b4a266cef51dca204c42783151d090be617c8ace896b133c18044ad891229a449f44858da62b4a23dc87f07c5091e56d824704050d665668639040604e40d5418f81ee063a134c359114609a2227cd410f6e3574384444d803a006403783850609112e56787b50b6d111e41a841a880f093c2d24401845a0f621ffc4d706150fee1b3804784a2011a1cec8cf15b10ba656d824f073a0ba21fbc24f0fa901a656586bb00d10fce2a38a2b0de50b5656681ad010e18e20aecad9159e057416a43e192761c82089ce150e4e044a197c36b0c5a0cbc1e7c075105d0efe449885681b303642a1892082f3353c0bc4037806e2b2a17ec77d0c550a6e70084d88413))))) (q (q (q (ReplayFast.packedGroup 6 0x127c56784890cea200a2bdc50f0f6d0f6656b84ef023e026c1ec41ef8f6a07ba2b8c07f12d907260e486b488972b3c2d08a7708950b8e3c5857e80930b8c11d8049040511162228ada8adf0dac1fb40db81b6262c05588770bb1156e22b8d070156066467585d881772b543ff8a770d0a02ea2a7c457092331dc0e6433f867e1242257c4ff0a1e171c257449989fe143c2e3831b0931150627f850f0b8e1edc24c42a99c720aa21ccce390731029e71c80a68a6f38dc1cc40638e4e018a297c7271c45149e3918062861335bc18440b98172351228dc0b91a8d002e05c800a8127024c6a2450f8126351a27fc093001513d62c084fe898b1604293432b8b02350a170c2e1065510c6170854e81b7036c19541278696049a1e1c0dd09890e9e4c1856e817b005405e439f802a10c207fc0ff15b90dde3d78ad2850f0a1c5674221926e0882004c3770011066e1d38ad481a70e7c56d40cb83362b5a063c0c70785031606580c4819f033c06944f1906616420efc0d703bd135607f8adc89a30d3c18b44c58e8219bc37944b586d61ba2248c5c7092112be1e08d37032912664c783c0892306541e04465948a134a230c6d91599115e06d854e88a30e6c2d144458282099a18dcad11a9a14b43b741d195a607363e28120839707440e581cd063510c6320864a82f311140bc442d9c2a387434842b59d9a17ec3b484d10ae1048e565812302a21d4c1074221911e193c110415f82be1e420bcc5b302f1018656b82b50cd60182004c211098a13b400444039056042c29284f687df250c2be433995ae0dac19c43ed933e2b5a1f0c46106ee00220b0c5c10b9504a60b0812887ab0d2c18b4215959a11a40a082150416012c28d43a794ee18221cfc4c9095d0dee7288ad50b8216da1a6c2130815046e2a1811b0c05048e2a381228687234435742fb912613d217ac2f5159e1ea456942f986920f8217ac2fb05ea2b3c53b842d05060a042c582f909c20d345684311954e2a8c16042fb959e168217cca1104ea28143ff853e85eb2aa456942c995ba13bc24f4017959e162424c87ab0581003e00b800f00262b741d3834c85230be424a424b92f20c4431185ba848b0dec2328008842b2b34025846909f90186140862d0cf6018403b41fd94d216b20f2c27509de10c20f1c5370a1d0616428818481df0dac07741df81c21e3a0ecce79124e39ea0eacacf0f6a13520e9c02f03e1073e28d81a4834f0a4411c406b8ac201aa0cdc36b07b106665668cfd0ac61e320cac44f131d061e50e87f508a1051e5678a730eb5043e4a186b081ff191c1b940fb95a2102c3e382c8817b11741cf824f07dd026604c83ec80c717442e986231c41009669b844e8003000456d400d86ea01e412584b48003018c565800d021e00045688acf017a00045688d7906122b4c567800d15961b4c31283d501fe05d46b188e909ba0b1c0ef8403004a2b3c2c74025959e2b4c369862519d60bd467e8ad11a6e2b3c56986d30c4a0f546a08c770332353c6ab81e3004a31843408804817b2b340a481591652050410580ff02ea04dc0d3897711d20b1c01f80db040631dc122887d01790096675858103fa042c2924001801a33ac565802518c20b841ea80ff15a625dc3e18d79061200040128c6105c20f54569800d01fe25dc369858f159d000663b83430b020bd4646882b021633f40ac8acf026e1ea418380010f9617a42f38ad90b0e13dc002820302aa07940e7407f85c20bd2012cacf001a016c03f8011004a20944c9407f80fe036c63b8689024101fe1ea80ff001a2b5c04880fb1596018c675897715a6291441280bd00fe100c17a8cfd032a06640a3410f801a043c0128186821f00340878c7701b60f5407f8977033633ac67e82f515a61b4c2018acf0f522b2c26e81750f86178441283c6830f043c63b80db07aa03fc675800d12ee066c67e82f508062b2c56784dd02ea0d0c569806300fe03ea087c875159e02f656985db021e1ea43be80bc821f00345698acf021e0f540a486d30c49043e0068d790612073c0ee810f00b62b5c1b686fd09e20cca087cd37159e35e41848ad319d62b2c63087a905c20f5407f81cf1a8225dc0f186d30b1e31dc17d8343191a322c415810b05ea195c36d8cfd02ea012c10587c30bc22b5c1b680e8801b0034567406b929618d2006c00d01b631dc0358ad115a6176c3d4810f04b6084c3e48acd0096050437b410f801a01ac56987a901b631dc2ed8491017b2b4c12d88310f9218cc31781490c02220c0ba888d03a901ae00680db18ee01ac56985db0ef9023e134824280d71ea4569401d8f52168453b80bc801b12440318ceb15960f5407f8977030e33f417a840308ae31dc1a1862b001a085404787c1004220d4569870b159e13740ba88250f86344468985410e4a07640e986ef003a1e8c56b85eb0f3a2aa4368830715462a9c2ee85ed0bee17d42f986e315b208040358ad711aa0d8c251836f15cd01ae56a810f08821ad4035855b0af601ec29747c1904a023c1e3462b87aa04dc56980ff12ee33ac0c38cfd05ea100c567845718ee0d0c56584dd02ea018c03f452f89921c120a3c12f016702cc0a3407f9a22344c2a0872503b2074c38587d5000201fc554862b15ae02443d48ad9040204445518aa706c614bc1b784c311aa127c56a84890b42) (ReplayFast.packedGroup 6 0x962160ce150e720b021a0c86b0cc50c0e56d838d06e10bbe7058e1d0d21074e11a81d283bf35940ef8d6283c32b541ae81e08583147c2e642a995522b72132c26501550a664b78d790d790a2e287802503d50a2643a86e28497105405085fb0ed21f4a123caa914ee20c456d84c9071a019c1dc851708e621d412986e3130e2a9c3768599002d08162688ad680bf017c31c41e5943e07920f3c4d115ad071622e839b038907963d386c50dc107862cc88b70ae907160ad843e82c72b5c02681c5045a176c0b141c580560c1a0e1c60503e906f626587a90dca0e241d2820d0229064e22e843903c9045656c8acb0d8a287c33a8193022906e60008e0882cf0214184416386d6058a080c16702b604020d3c24b1cb1069668385ba82df037c243416384161c320abc57b0a82263c3e7413f8b0a04ec139837c82672b741cd84ef06e504363c9816a8213142437f8096820b3bb477781ff13ea1882073c7a90582039c26d859b0ce60e02074c36d0dfa026c07440ed8bbe2b5449d87cb06921fcc0b240eb926e223c42f40e9806a03a205bcadd095602da071c163048d033669b844e8167130c1b7830281433824175407d871a1e842c540519c5238ac44e88a11136227c31182d280570444015404f95b6135c222403d87520424076402b8c5e00aa01dc77f15b500ae5c1804d04261c0401e8ad5009e015455480eb1d9620c47908add143a00ac7008cff001631dc22b8d070b76146c2e38ad706d623544ab8e511d1a1ea456d8edf0f3613245538d7905b200ec0ad815702b205ec77e8641115634dc24484a9094a3504227898f0a4e10540288adb049e20c450e804d00f213a41c385e507fe06e4269846708aa0334086807d0b4a1e6424a823701c60412028cad10d7a1eec10682371c1215141758b5f0fba1b1c37e80031c2a0284028823a807700ac700870119fe002c63b84571a0e16ec28d85c7009a1ea4109803d15aa013c50e8055155220c456d879b1af20b645538edf01d63b2c790873315ae0dac46a89571ca23a340d48645036e06ec01d852d0f7602cc77e813315ba13241b580790e1a13f41ff809d10ea093c32385028267353418d898f0a4e10540818ceb0bb225bc35e8e09014214bc15488ed1a6e25b2082c5530d8d02867768eef03fe02844fa86210c1502ce56b87010426013410280b30c5a08e2075c77f15b501565658675075d013e56c803d15aa2aa43bf8ada80772b4403c84e90282135c1ff803b072900ae5548add15ae00f456a82e1009e2b6c13b804d0f52084c380899f06d6255c3ce813f15520a24145834711aa1904264849f092e122425484a500b606a40d28467037a015401581c3038a0d0457340558c7a15fc3068acb01d618940998524809f2b5c026821306d6255c01e8ad505c21e7413b870115aa2b6411e836b12ae0d1c18c8add070612ac420805b00b201541e488ab009e06ba073c7a90622090a054c3a301fd019e264838d093d00f6317893b15b6168456b870104261ea4026810514ee1e6c01e80e71596019c5548add015218341fc829909761f5c0b7801d0a621a820b7c16f06d62b442d3814109d2085437f81e703c20cec328840080cf01341098ad70e022b6c082879b007a2b2c49d80e714ee0dac4ab85a10f5200bc5548add0152190430680eb037e001431c81a902ae1e740d38066820b2b5c026821306d6255c49d8adb0b421c043d48ad905de2b2c3cd80e715522b743bf80a9099211d41c6849f0c1a122407581bf0c72240c0d489111256101c0bd40eb80de041407542ef95ae084c026879b00790bae29785ca836724ec300403d8a8e24ec3438601012200f2054c0a9025d04ce0d9813285cf2b5c27783c685c3170c56b423b95aa3944266410182022b2a028c7a91a6e08346a084bd0d7a11da027cad5047a12ac173804f04760bac177805101d5040633a82e081cf040407386008373194436b41038cea0fca059cadd1652250c3808213009a0eac3bf818b15a22b6424487c5041a1d6c05481030372184a054c0a9016506e60808606836b29bc0ea418b95ba13241cd849e820712a40da81b9020622bc0c584eb07c1040e037810306ca03aa173cad5047a12ac173462b8f8e09a2312c1011209188e3e387bb016101b6036871f00a603ba24eccfd159a156c166849c8a1b13bc314448186d618c2154ce010a1a120415484cc88eb2b6c1c6847486470c8c01786408b4b1ea42d2460f863634e422743cf95ae0d9c0a18569079e1bf2304caa915ba132445546018f52183a2fbc4ab127d164602685908beb1c2456745f386d6238a2f6c62d052901a60348aca8bd31aec3a240698f4e01a22f0ce0b0a190e161c2863c86f719ac4c9416182c20dea242c4c512da20ac22f41fd891207f20b3c167090a2b322e9ceed13ea3bba21fc43f03c9011e2648046814f1a0c2a580a68ba3176c3d28642833302ac0cc8cea8ab733f42ad45cb8b9a0aa42a5c6231c3901061b68040863b170474385cb063912764b7878506550b865658a2b0a9502ae170898b015621dc03f41cf839e2b32184cd37159e231c184852d1a9e25b21c4c48914d212721a0c341071116ee4c586eb01b516de4b686eb098913a610584e88aab2b445678d370a5a15522d9cacd037a06aa2c8c04b08f1162626482510fc1160626487b28aff)) (q (ReplayFast.packedGroup 6 0x2b2c1bb835880472aa456e8adb0992008c0b6802715ae16241fd876d0dfa2b6c128846915ba2b5c0b68a230a8e20c408b80a915b60944234811700960dd41578add0992099c09c82b102221b3c42f40a995b204442d5823902862b54161829c8147176c06e816e8113399431380511ce101de73286110bf239c418a8e4f0141014629b854b073100f656d846906ea00f4181402780460dd45548add104a2b5c0138ad515b605b426485890eda1bf43e6833d02860274161839e804f2aa456e8ad700462b2c0138aa915ba24ec56b802300a22aa456e8ad7104a008c56d816d099216241c680670dfa1b040a1405195b22b6c0b6846904a2162412a86fd022d010e25881d900a100ee6468657191500be56e84e7094e019a013cadb09922044025837508d209442c4816d0dfa0abc04480470646087c021402395522b74412802f15522b6c56e8023004e00ec03e8ad50efe2b6402a86750d8a1e9c1f981bb1d960c5472881cd0bb6050476f858f04b6084c03b83a1084621d40e781ad031a05ea03bcaa915ba008c013802f15462a9c2ed854702c6288c41884cf00ee15fc2568c610bfe039c42f4077804e19d45548023005e3a345518aa7086220c428f8e010f4e35e470a8f211dfa3994256825b09b6110c3be87bf062233fc2b58d07128e099403b81568077008c56d81411dbe00bc01386c51af22aa456e8c7708ae13fc56b8e8d067601f456a877f1a6e2b647658093007616ec6838cff08ca25841bb407d8a8e288c41887a7052616843548ad9062201f203bc1ff0ba62ba2017caa915ba20940118aa900ee2b5456e8adb15ae00bc0e6813e805f2b5c554877f15b2050456e833b005e0b840c081bc80ef2aa456e8825004e01dc56c87a7050d01de5548add0046133c56d8ad70c7e08d40c081db1325009e5548add15ae3a344128aa3154e009c7658ad919d60aac27f8d791c2a3c8477e8e6515b63b7c3d4807718c202ac28780a315b62aa456e8825159600bc01140a39c02147c4188a1d007607342ed80a315aa394418a815703fe1cd42e9816f070218ec0b585450a7e095c189894305c9028e2ed8ad9143a20c43d485a114ee24ec12a865d011a0c4433984c080772874418851f1c02008c0a08aa915ba38547908efd1cca0cec1b5852d0146050419d87a90b4229dc00e893b11ba0efc06f803a81472b547288315119634dc2fa8d4102d609ba017cadd15ae0dac01783f70152101203bcaa915ba2b5c41280a315521ea40138ad90b4229dc03b8831143a1ffc29f83110b15028e1ea8ad480ef2b74412820480bb2b7456b84b5041601e41b5812f008a1e7c1fb80ad01fe0174320403b82820b4c19d402795522b740138825007501b603c836b0915009e56a8077127616843d48aa915ba2b5c727851f1c0233ac1558acb1af2008c70a8f211dfa399456d8edf07d20e3401381cd079603644128b831d1a1e842c782470dfe0524766847d02ad009e56e84cf15b60e340a0869b08ea097c105807906d61c7c1fb8569004e01b441785650406028c07f864702aa13b424d81f70bad01de5548add15b60e3401181411596097c267820b00f22b5c11a81d308fe15a40ee807702e607d412b84890ef2162c3d44113904a16f2028c69f0a3900a63d380d701c20a32011caa915ba2b6c2648029022600a45548add15b6132456b836b089a2b440288e8d062a38546bc8d4d0a5a153c27f85c90046380416c851f0baa1e9c76f8f211dfa399469b80930636263c46c86830bf20a1c08885f51ca21dfc0b5873c82272b644128182805300a470a8d791a9a2b44296854f09fe17240118e0105b2147c2ea8e4f082a2b540288a2310621e9c5548f2115ba3bf47328d3701260c6c4c788d90b9a151c2d08e8d0d5214ac449847d104a0ad2014c05115aa008c418829280472aa456e8adb0992008c56c8029104a060a014caa915ba209456b836b00a22b544cf846301221a1a011cad100a21b143d38aa915ba2b6c2648ad702262b54412899f06d61134170825b05ae146441a802304e6084c015809b06fa190409e857f0aae165402d80290cc20a22089c7a7050d01465548d4d15a214b467582ab09fe172456d8efd1af2014470082d9039a31dc08980db15b23b3428783e915ba3b7c79088251d1a1552089c2b715ae2aa456e8adb099220940c18ecb1d1a2e0c70a8d791a9a2b442968ceb055613fc2e480511c020b6428f85d50f522b2c3998edf1e423bf41b5844d11aa3184055836f0a1e0c6c4c78113041a05aa15bc051143a20c43d48ad115aa007453b853111b901465548add15b6014415b80511af233ac155837118c202ac287831b131e12643d48aa915ba2b5c565873315b6132476f8ad10a5a353470a8f211dfa39944128b831d1a267c0c182d70efa3b2c67f8c770bb20dac226896f0d7a34dc2fa873900c625b415f816b12d10ade56c88250efd014656a85a11c9e35e467582ab06e23184055850f0636263c24c87a915522b7456b8acb0e662b442968d4d1c2a3c8477e8e651d1a20945c1899f05ae09743be8cff18ee17644b786bd00c60b0420a8e710c2234dc028896d11da0bbc72c86271cda0c744278259066e0adc6468c8b0216104432b896a86e32b5c5548add069e209418b436f99d602ac56e86bd000225bc281807f148a33fa1b2ce150a3e) (q (ReplayFast.packedGroup 6 0x20456c8d3701260e3402f8efd1af2013c70a80051d1a2aa40a480cd095e07ac2ea81e701b1017602e898f05fe17545548adb1d1a2b6431f80010181039e2688ad680fb209406d80fd15b6079c03e40e3948a222a06dc04115a21f1409040b38e761b9a020c0b304162b5c048808115b22b6c1c684cb01b6010407980e281b7020456c8ad701662b6c1c684cb02821a6c073820101b613b409440db955202cc073808115b203b47008ad71af2147c70a8adb071a31dc22b84ff000a3a3408c8d371dfa024c2e382d90baa036c56d80b301da01f407e40db99d6036406d819482532b6c048836b00f2159c26f85f303f2055208cc619052a0a0426a40ed89a22b5a073cacb14461b143d3808115b22b6c1c680b301fa2b5c002875d15462aa455380bf075e0544067854702c6168449d8191091e03141a4826b0fe61f2c0f981b3038e046434740e395b611a407140b5887618b42d140b381022b6456d838d15ae1d7455484a301220d8c0b0820101660db4025810708d2068c1f88302816735e46a68c7708ae13fc568852d0b9204ec70082d901022b6456b816104021ccc56d838d0eba2aa4251809106c620c41f48edf0252393c5c1800501fa14a47468ecd1c2a147c2ea8415016604ec56b875d1062020455480fd144602d2059cceb0292143c18d898f004603642fd8efd0ed210ec5028a0d1412056c22e861b05f602cc073886b0bb200dc67f87a902621e5c16b843301d902d65688adb15b200a449d80b500cd04ee56b875d0275058607e8ad70eba04ec5658a230f4e20c45c18ad102c212242998169032e24ea0b0c08115b22b6c1c6860882772b5c1a7812e82532b5c3ae80910671047e17f8527018103f656b875d15aa0d2c097408185522094040800515ae02440b740818276001408f8ad7055202ec1a5816102c603143ff8a1d14ee03f40f3808112c612543a8812881031e240388875010105861548825000a2b5c048816102df20d436580ba82c32b4409d80051276287400e827b033e17d4284838103e614f42914157882a17ea086cd631aca0b1c086413b8552209456b8ad5069604ec1b5857c829333ac0a480db0f86048463b408195b60504265820b09f608e40e780810042191c3208aa906e504fe2ec84908277024456b412d90ea06b207ecacb025a19d41548adb027629dc07e413b95ae0aa456a8adb025a1d7433c8338825b2b6c15484c9025902a670080a8825b2b5c3ae8acb15521b143b2857f0bf904a61ee82f911b9045624a8114823f2b5c04884f3000a047c17a86cb0175047e56b84f302022b52089cf2115ba3b7c56d823b0e9e06e43ab41078986084412240f9950219fa07acad102820d6a073cedf1c022b641f48ad10a5a35347908ecd12de1af470487571cb239cc742884f10263b9477a820909f20a14768841102c20a6c4768d3712d900fe01f81ae81b32b7456c838d1c020304000855681973b3456c8f2115ba396c7398e85109e204c0898ed1082205843bf8e4e8183147c70a88d90d063b7c56c83e91d9a3c84704875700a208ec294824b0efe393a05fc5f715b902f656b8281019502e63618676816b065c244873a8133288c39d8196810f167446e405f8282117426b8087042e2b2c1748091052a0a0c1c58acb02b6050432382710252017c01c40618016171c69b80b880bb353c3b7820b0f52168449d805d01b207ea02ec07901f200fc048836b01e9008e7008e150a3e02fa002caa90009003e10182490131001656d800f15aa01740118add016a0dfc0028ad700c219ec174405d95ba008c2778ad6801f0174007802315ba2b6c10380c10316039c0118add15b6030405a858d031605042648ad7025a041c00880bd076a2062083c39b08ba047c3af83b10a2d039e114829115b1017605a8adb000a017456e802309de2b5a05ac0e7016a00140118ad701220ca2073c0b501ce2b54080800481cf008c56d80b50316003c24487a715a214cc014893b1062288c0cb40b580462b742778ad6815338243ab400f95ae2b7456d80231596039c054810702820e6c264845d000a003c39f82c90b1a19ac2288831087a10d43a6879106f20da41af815b1016085c12980b50eaa0d02096cadd0cd623c2083c0a901ce2b6c02e80048153039c00280a915aa040656b8091067102a656e802301522b640028ad701220bd417340a995a2073456d80e700462b741cd800515ae128c05440e780462b742778ad6818313bc56b40af9a9a266a056cd3702cd02a6565820108760dac04884ef02b6114c1998363084a00244358037025a02bc1974027920e14fa002caa915ae008c56e84ef06d62b6c206800515ae008c56e84ef073613241b5801f038a09d456a8acb0b4215fc56c823507b2064a002c02715ae008c56e84ef15b61ea40c584890a620dac002822d07de20c40548add00462b5c56d883109de1ea40c584890a621dfc56a86ff140a2372054cad9143a041a013cad102760fdc1bd400580462b5c56d8add09de0e6c26487a903161224298845d00120dac0138023031612243d4877f15aa1684343830d127602942cb81bf159604c4002890302b610ec0608176804f2b640808a1d0eb620c41c0808d11ba14fc4a18b5f11c22b5411f87f511ce1b1c14088cb0952000c2b4813d004e16a42bf85b30c79009e56e8ad5061e) (ReplayFast.packedGroup 6 0x7740ed87cd15ae2c6404e85690dfa05f419e8adb0c8208ac168893e80232b4c00886d1159e1ea456a8ad10f862b5c35c836d10f60b5c223810f15462a9c2ee85df009e2b643bf8ada809f287413087f5030e14fc2f7808e802b2b4c5548adc80232b4c56a8acf00762b5c111801500aa2b6402781dd03b61bf418c80b7002207da027c015159e2b4c56586c5037e288c2a38151019e2b340028ad70f522b441b6804f045a17741f78831068604743a981b1041e166c5518aa70f36180c33f864d0c9e0ff2027cacf15a6005402a803b04462b545658ad706da1b1456c87a904b6084c0278adb046215a402d86fa802b005410a8ada802b2b6c56a801515b21dfc5548ad2802b00ec1118ad3159e2b5c56a8ad103a2005410983070bea0db43d48b830d720fbc0fd855d0ee611ac12185ef030d045e56781d118ee318406d82cd03fa33ac64685e710350056566846900962b5c0e7805901d207dc00a811684472b4c5548adc842331dc0fecc6100fe0b341088cea83f728742a241d3959e2b4c3d4825b141a13bc0be87c314222814568860b0c5224fc244876100e61a8a0e1ce65062a1b720d1c3270c3e068c0c6c505022206320d1cef51dee074c0d141b98e6615c20b9c207109e3b7c2e08209064e0c543bf8ecb02e5045e56b88310dfa11a41b681f711c208ac1268117046500ee569803b15522b720b3caa915b90176630805d0446059a01dc1b900762b4c0e188251552240456a82470575070e0dc838d15b506e601d8ad3104a070c56c8aa90576122456d86e50371070e1d28ad9159e00ec56987a9104a287456d81fd0ec106e611b8ad080772b5c01d40d5940a1542039c0d501be1d0a01dcadb15a600ec5548825081900ee5698825155200ec478803b15a62aa44128073074a1a5a039cacf15a600ec56c805517062aa43d4882500e2119456d8875159a1b9426583a3074205041058569039e011410680f500e6070c2b940a79596151c3d4893b07f211c40fd403b80762b4c554882515b60e342ab403b95a62b3c5688aa315521ea44128ad9143a00ec1d28a0b12c6258415d846b06ee1224566802b018a12542ca858b0ca618ac29f403b95b62b3c568852d18c210c46a681311c0235e416c8ad30f522e0c41281d104ce2aa456c826505ae2b3467f81910a1e0c6c4c78527060e1eec50e8ecb18ee3a3455381fd1a6e14c46a086bd1c1214bc053826f1276250c0828e510472028441a820504761da401d82cd0b6e23b429a8e59037109be56c8a1d0a89099656c8a1d15a22a9c5518b830f5217742ef8831142a2b6c56c8a1d03fa14c411d854304ca24dc2f886370b15099e56c87a90176001456682d70bba07a2132c85f10ba09a43fa87588497132403a830a84772b6432d820f0ff61c820cecad9143a29dc0ce405d82ce158c26e8ceb00b9067649d87ff10b21a4c3fb839d0a7e14f40ce823a84932b442d887750841091e24486fe82bb2b6453b815c848b2b541ae820f0f42240a0b2cad50b4224ec15c8ad10f2e199c13d81650fe61a320aecad9143a20c43d4893b07f21ffc34a850905f2057428940319cca0c54018423b8ffe29dc336867305f2083a117ce8d02dd07ee5658547019e288c0fd81f281631934058422998c2066424e896f04473234645882b0ca2117a10bc2c5096507be0f78aca84231d4c27b420d8c821b920dcc207109e2b6c76f85ad0c3612ac76581b8841317042e24207862a141a102c3150bf5080e1a2808c84031c4c33886bb07e507fe49d896112c607cc46886a6836f2b443e184f103fd00262338008807f06dc01f41ff95a207cc345840a83f720dc1d941239cda147c4b2404f875e2b2c02786df104a111c076811d024507e6049812883ef0db42b4841a83eb084c2c841c784f61f0c49d819f04aa1a345518aa70d16071a0ecc96d0f0a07620f4c6d1148a13c437141e7853613dc0bc41d998c225b437784c5090a037c27b41d387d22b6a0e6c36b0a31071e0f4840a833310c40cc41938e72064a0dfcacb0f6a013a09ccadb0272102411741738bf61f443b48ed10c3e3b8c77b817280bb017446341b98d7e06e20dece1511b2147c3418adb15b20fa47668edf018205ba0c8c191015506e6206818d03673bf428241af89f206320d6cef103473b2c387419790621aaa0c6c103031905de08187d1044a3b440bb416f8e72382403b8e1d0ed225e430d808902dd06563b989188327147c3414177850a05da0c8c6eb0f1905ce08c8172831b03f4112417789f203f20b9c173044905be08c884f02de08920b9c50501f905be40e80fc82d3187c0b083e91db90526768814882c7385428f85d482c3204c30e414990263b9a09fce710c2104ee7388e86826313fc2e4400b80161722094c4ff0b8d048600585c682333c8428541039e42088a07ecf21064903ce209865881db250c3ae857c801f003c56d40d181a20b8a073c0e10785036e09f8ad281b316a4569406d802201b2066c7b50205019e0338adc8173177c05c402980522b3a063c5e9159902062868adc80fb1744569405d80ba13d202fc83d018d0176055832a808301045548adc809f0d445654041904a020456c80db15b601f40738e0119d60aac27f8ad71a6e024c2e3838d00be3bf46bc804f1c2a132c00280fd0082147c02e807d19d60aac56b80db15b6)))) (q (q (ReplayFast.packedGroup 6 0x149c70a88d90d062b4c00e802d1062012c7288023040a2b645548edf143a3b2c77e80890ee61cd474687690c36063477a865f109e081c72c80a90002151c0f2872d029a102c3e3802b018a016a044c00d0a3e38045678ad10a5a31842188d4d02622b3467f81910a1e183c1db828b0a4e385446c868315a600740168831009639440118ad9155228747658efd011e1eec3e3802b1d1a02241c0808d0df2250449b8105146a18dc5748a6f03aa044a047cad3159e2b6450e8ad110622b5c2fa808d12860dac183822d0af902265698ad10be9012e56c827b03fe0672016c831004a0174016887b009500c632a83ac805b00945698ad1003a01740188acf00762b642fa8ad10f861e5c02e8a1d038e00b4183405d89de2b5a018c03115b61dfc02e40778efe2b6a02ec025159e2b4c568803b003a01dc5678ad3001a017400e40778bbe17743d48ad91062287424a819d005e00b43b9855d04861f2c2f785f1101e05fc068402d95ae1ea41c0808d040614fc4a185f1047e1fd43e582190cda18b4159802c80bb2b343d48ad91062287456883070f761f1c01580c5005e016c1c08a090df1016e3d487730eb6051c2ae824314de16541eb871c80632aa4569402582ce2b4a00ecad3159e007402d803b004a00c45678ad3000a2b3400e81ef15b22b2c02e849301e612fc56b405d95ae00c40128acf15a60014566801d03de2b6402e8025159e2b4c0028acd003a2b2c01d803106d6076c209866b13260fdc56d405d817e0bf202dc0a715a900c65678ad3003a00c45678ad3000a2b3400e802500d2023c5548ad28063029c56a402595a62aa456e401d95a600ec02d805d003a01dc56b8acf15a601740398ad5022200ec567800d15a60014566805b00ba00745548e011c2a31842188199051623643d482010002147c2878129004a0edc2938683006101de56c807702222cc4554818315b501de56a8aa90dfe04442448ad900ce2b6a039ca770dfd00c639a8b3115b63b7c0c18ecb1d1a0dac1fb87eb02de025c77e401d801a00ec02d8ad300ba2b3c0028ad1018e00040548e0118c210c40cc828b0a3e143c0948025076e149c70a88d90d062b343e1869900ee3824044801d15b23b34413803115aa168441287a915b60e34271815280630e3c412851f1c2a297c21b877f1dfa3b74117401d95a2007456a8e511cb200c419b873515b63b7c30d8ad1003a2b5439a8005159a1f0c34c838f104a399474687b9064e3bd42af8183035a06ba02ecad715a60444039800d0a3e38546308431159e2b4c00281990a1e04a4700805b013a35e416c85d51a6e113c0f58d4115b62aa456a893b19fa2b3402e803b00b602740ed8adb099219ac43c824f1325017677e88310da229142c784231d1a31dc3d081fd013201740de409995aa16843d4858b1276066c09a8098813b016c567800d15a601cc5548ad51276318421880050332143c0948acd09e233f428f8e151c022b4430788250f860edc0f585d51af202745678ad315a22b5456d87a90316122429880d4813b3bf441881d10da229141838c771d1a17740fe86e304521af40de40998fd22b52039cad302222b5c56d887b0efe2b6402d803b011e076c0ee800d15a613245678005159a1ea403c88790fd60dac3de8253049e0274418809703d21b445228a1d0ef617740768423094212b4039409783b619ac10b818a811f2b5c56d88250efe2b641b58acf15a600145668ad10f861ea401788310da2287435c83ef0119016e56e8aa915a5014e11f80c280971dfc56d402f8b361eb200ac831013100465668cff037100360068011159e029c569400d802a209400a803b15ae00bc0ee81db0dfa0034116841c801b00540478ad3001a2b5c017803b03b6077437e80111552012c01e8142809702fc1cb81f6807b2b3c2d0893b0f52165c1cb87a10dfe01cc122402f9af238046a68c6108622b3c568852d02620b6400a803b15a6003456b804b04f209fc69b80930636263c2938011009e3b34047803d04fa2b6c1f48efd106a3a343d486d105ae074463b8aa90a5224ec76f80531c9e105402d8acf15a200545698ad7009600f456d86d103a21ea43e186b9155200bc047405b99fa066408b813703b2382405088ed0bf614d43b48e590c36141c40a818c80a72b4c0478adb15521dfa025cad3159e1ea401e8ad10da21f0c35c841c807b2b6c569804b002a2b5c02d8acf15a22b34116808f03a22aa4017c10704f200bc0b686fd079e092c029803c80b7012c116841c80972b3c56881d1159a012c5698ad70f5200ec12d8213012e03a402d851115b5025e01d8acf15a6005404787a904b6084c5548adb159a012c23481cf00b2025a05bc94507c9025e1c684c913261b04033404f959e0fe43d485a112761ffc08d804e811f004456c87ff159e29dc0068ad307f21ea42d0893b02361bfc0c48096809f29dc084401593522b4a006c01508da005401d8ad7001a00ec567801112762b4c1fc8aa3002a023c0028acd15ae209455380b70da21ea416b85dd0de2013a05bc00d15a1023e56c8ad7000a2b3436887a915a21f0c43d82d7066a09fc13c8adb159e00442d0893b0efe13240338589102212240f883d304320b4c23587f3023500360ee81db001a0c7a00ac86d15b9003e10f800e802300440888ad280232b5401d80150022) (q (ReplayFast.packedGroup 6 0x206c0ba403d80762b3c0068ad3003a3a3477e851f1c2a35e47008c61086234dc0fc82d90baa009c0ef828b11b21a0c3d48ad91d96057405d87351ca2008c10287690c36063477a865f109e081c72c80a9000205d42a3855d0eb6051c40d81e514de1654397872d154e18841eb834280632b6c0ed81dd073600c456b80b502a100c656d839b0f522b6450e84ad141a1d82017c16715a500b62a38a2301cd009e569811100623bf4567802715aa168449d8adb005a011400e80bb001a2b4c01d8025005e3a343688a45084620c438d851f1c2a35e47008c61086234dc0fc82d90baa1ea412280df0066151c511835507b603ac55380b1120900ce56d843119d60004055828b018100c600e8acf004e02ec56c803b004a00b456a8ad303b62b5c335805d05ce264c116803c804f0094017802d00762b4c3688adb148a108c5988aa9006200cc56986d1004a20c456787a9022207a42328a1d095a17742ca8653004d00ce56c8111030500c6569802500762b3c598883115ae1ea4335805d059e08e424f8ad91286122450e854503a604942cd866d04861f2c1888714805f00ec012802d16622b4c56d8acf009600c477e800d0a3e385401d802d1af2380463084311a6e07e416c85d5159a33fc0c88093089e07ac46c86831a8220c4569801d1dbe2b6c5678733009e00ec5698025005a2cc456d8033005e04440c1404f95aa393c05d893b0a52008c56c8ecd1d1a17ec1f487690c3601140c68ef50cbe213c2838e590152000405683cd0421012e02a80a700b62b6456a8111030501165548ad2805f2b4c088800d0a3e385401d8025005a35e47008c61086234dc0fc82d90baa2b3467f81910126113c0f588d90d062b4c00e8ad9009e39440118a1d00661ccc0188efd159e082c0ed81dd166220c456b8adb17062a9c5518e8d008a2b6c5668141019a06ec01783a1084605ec096402f8f52012c2a380eb005e1b1c23787770369012e2a380eb0cea12b42bf81d5024a16d404686c7047e250c237863d0f2a0bc2022cceb0002011403f80a91a9e25b472c804b02e6108c320806d053628d4051807d11da023425b86208097003428f8e15007600b46bc8e0118c210c469b81f905b217545668cff0322024c22781eb11b21a0c569801d15b2013c72880231d9600040548e5900623bf456d8acf1d1a05cc14d8113021a23b2022cad3003a00ec016804f1ca2003400080a91cb233ac5668c61086233fc0c88d370126113c0f58023143a00c477e851f1c2a35e470081f905b2175446c868310622b6c56787a903a200bc63b83811d1a14fc0b987fb03cd00ce5548ad2806300ec5698acf004a00b4566820b15b605040ed81dd166220c456b866b00622b3456d845d073601740ad85ed08a22b6451282d50436080a018c055014e2b6456a8665010100b65698aa915b9009600e8acf005a02ec7668ad915a62b542948e4f004a2b442968c610862353409887a9001a00ec7008aa91d1a00c43cb8827159a33fc76f81910a1e183c14583b70a4e008c20a85fb0ed2186c038801d159e00b405d8ad9004a2b4c56a83f915a200c456d838d0f2e2b343b980e101ae2a8c053800d0b4224ec3d4843b008a00cc01585870a9a052c11f804b069203ec13540719dfa063477a865f109e141c72c80a9032a0002018c00d003a2b3c0168ad315aa0fe40188ad5154620c4568827b0b4224ec3d48a450e3605941a488b30cce06dc06f87f90ee21cc43b38949016d00c600e8acf005a02ec56c8adb07d23b7c0188efd15aa2b4c0068e8d15a22aa405388311d9a14a449d8e4f004a14b463084311a9a04c401d8e01159a33fc39981910a1e183c14583b70a4e008c20a85fb0ed2186c0c68ef50cbe213c2838e590152000414c8a23010e0842018cacf001a2b4c00e802d15aa0fe4018883115aa1c6c0b283490cce037c06a4031959a2a8c56888310b4224ec3d480450f761f1c015804b07ca0f9c4a282210061011600e8acf005a02ec56c8adb07d23b7c5698ad5014e10ec0128391001a01747468ad1155220c47668ad70a5224ec727852d18c210c46a68131007638045668cff0e66168c0c88d370bd6143c307828b01520b041db85271af20c1c72c8415022e141c2fd896d109e0bdc476865f02c20a6c77a85c102ed00b65698111004a00ec567800d15a60074568802d008a1e5c418871b00e21b4441881e908ca28742ca85f507020e9c29f407195b212ac74687a90f861b4456b86b9148a2aa477e852d18c210c46a681311c022b6c1c6876b04921cc410780830ea633ac00080ab0a1e183c145811e808b2b3c569804500aa016c03b8ad880b72aa45694045808a016c3bf8ada80b72aa4569404b9062224451a86f8808b2b34006851f1c022b3c568852d18c210c46a6813119fe0644287860f076e00ec012828b0a4e385446c8683005a20c477e801d15a61ea456c8ecb143a2b6c76f8aa900963944011820500b60e8403887730e6a19cc74687690c36063477a865f109e081c72c80a9000204dc2a386c502b2011437981bb029a0d340d4407195b22b4c016805b074a01c4012803b091a2b3c568801d1062012c3d485f5143a20c41c0808d0a7e250c4a08937047e18dc16f82570485016e006851f1c022b3c568852d18c210c46a68131159a33fc0c8850f0c1e0edc01d80250516) (ReplayFast.packedGroup 6 0xe6c2648617148a107c212842f0b2611e402f81450702138410d859f0482075c3a340b18e222b4a057c4d902020012056c041159a291437140ab95ae010456684ef01e501de56a80ab000a2b5c1a5807681571c4456940a9927609ec2a383ba80a3014400240a7824e0012015cacd0da200aa02dc70700b502961138004808b120c02240a3845a0fba036c6790009003632f80098c360024006806d010203f2008c081002101ce0408072805b020401640098102002200fc081003d027e0408132813b02040c540678102019a04dc08101fd02663348adc812f020420640938102155a047c0810a050236040814e81170204478408995522b72043caa915b9015e0408056810b02043244083893e02065548ad280ff01fc56d407185e62b32017c071005e24a4395402f80e200ba03fcacd0d76083c3a0855900fe0a3a020c041000901c649189250881017e44283bd08f101060208ad28023197c008401d95a6010402f401180221c3c00e807080ff1e0c359407d8cbe213c027c1c3009d01de236831680e7055c2838769109e186c32f8009001a01c607e806d89b20892027c737009d019613484e480c710a456a405f959a109c093405d959a11f428e893880b7087425c8583009a01ec38140558ef6083a029cad50b3e24542634051809a1584382403f95b60e341ba830301a60ea40a2803e809f39947278123027500ee76f8e651c0211f43e8832700760cb42df829b0d9a061422d80650191012e568845f01f21caa024c14b051d01162bc80530ae900fe0c781f50fbd00f628d8120804b009428d40339a6e07e2018c5e1034d00be395892d0881007e56c8ecd003d00b63208556803f05240b48009044a03f4006801f07d23b74387402b948a229a00ecef10039009e69b844e804b156c22b81a4803f3bdc0d9401d9dee13e2008cef50205003677a81b280133bf408c4007882a04fa002c00515522b4a002c005007a2b6c003877f15b1001e56b800715a200f4002802f15b600c40064007800e2b3c01e802c800f00f4002802f15b600345668ad70b0a09dc0048ad30bea00440028adb001a00f456b802f0b0a2b341398277007e19040bd81f1027a001a008cacf004a2b2c5698ad7001a00bc01e80050b0a09cc3d48adb09921dfc1be83a30c1215fc24485950229002656880f503020832003cadb001a2b4c56b802f007a00142c2827704e603fc56781d118ee09b441a801f1dfa0d1c7468acd09921dfc1f68609060e1224109802b0066001c50f86750afe1d2405c8495104607b42b6823f10ea04e41c2400795a617d42448237097a2b340178adb001213246bc8c61086233fc0c8850f1a6e113c4c7833f02c6350435e80271c2a1ce46a6852d0f520014675801111da382c1778051040a00742d082dd05b6090c003877905aa06ac04588ae807f0014006803d15ae1614139801306f900c6170803104ee060404d820c807b2094017401d9c2a2b6c6bc8c6108622b3467f81910a1e2b2c3998ceb00fe25bc290898f1ca2012c0068005068e2b4c0178edf1a9a00444768e0b085a3964103884f066e068c104801d191620ac085816b0c36063477a865f1d9612ac11e838d08920f44024403b9dbe3b4c7718ef7072606ba016c00d15a61f0c1f68306800b00bc4128acf007a00b40068ad30f5200141f681a1159900b601f8ad515b60114566802d0076112c56c804f0912019a027cad3116e22cc1658acf0f6a168405286b70a760d241fa87cb08d600ac131403b95aa00fc5678adb0076122453b806715b100ee567803d03a231dc56a802d15a62a9c3d48d79172e011467f8acd0a5200fc2d0858b00761dc40c4834900be0b4c55187fd101207242638501126a04aa016c02d001a2b5456783ed0d0d012e566873305820bac10a80af1c1500b60228acd19fe00f45678ad50a5200fc56d8ad31af2074463b802d15b200ec244806680772b6c56c8ecd1c9e31842188d3701260644227803d159e14b46a08acb0e6633ac03f8085013e07e417f830900c610543d4802f001a2b5c0e28efd1d1a2b542d086ff0b161de40aa840302f2382c17585fb0ed200ec12f816d1a9a10b41b280ca805b2b5413d8acf0f5216840c48073033e29dc3d88577082e1f2c1fa802d03e50116569803d0da22b3c3d4800d07da0b5a01fcaa915a500f6569803d15a200bc412802f15b6003401f81db15ae15bc202403f95ae00bc56d84cb001a21e4127803f0746101201fcadb02fa155a01ecacf017600bc01e803f15a200340ed8adb00762b6201fcaa9007a00bc56d800d007e0e841d18404807f00f42ab8ada807b2094017403b95ae08d41be4033807e2b32018c1cd15ad009656587b5004900be56e8aa915a500b60f1820e804f38540c940258d92210a00ecad11a9a14b412c400d95a60444006851f1c2a00ec012802f1af2380463084311a6e07e416c85d5004e00745678ad30f522b6c76f80311552011477e86d1148a00b4746842319d600cc05580bb017e00f2022c02f15b60e6c01d8acf15a600940138aa916622b5c022818315aa1bfc24482c8808b1ea456c8a1d095a28343b040319dbe2b6c006851f1c2a00ec012802f1af2380463084311a6e07e416c85d51662009c0ef801d15a62b3c5668cff03220a2c02d80311dfa3a3401e818315aa02ec2d08033037a))) (q (ReplayFast.packedGroup 6 0x1dc0cb80ab00822b345698a23005a00443458022804b00a4264874b01260164012401780262b640558017000900b6002801315b2005c568401580262b640028acb002a2b4456780ab002d00a656d800106ce16040098ad9071a00140498035054d0056565801315b22b4c56d800100ee0d9c5678029008202ac3d38acd01b2019c0518489002900ae0188006804b0a8c14f83e2802700845698adb099200041b3825100ee00145678041159a13645c1801d148a09e415182a504fe108c0478025002602140f883e304aa19ec5688035028a138414b840b0b0100060008ace80171b44005402389e202a2010c4ef000a2b3c3a68000803f33ac1558acb19fa2b343c6855b0b5d00660028091159e0004002834b09b21ac2006cacf0e22003456c8019000a01040008acd15ae1b441b380230e222b6c0008ad706ce011c020821b003e0082011c06f01ee02440788005148a0ab401f4021801a2b640028ad109b2005a00ec00509b21d2a006cad70e2200340008ace801b0034010807715b60d9c023896312c2086c56781c1057a0072009cadb00260e8c0114025800a1d2c13f836715b601dc49e810f0f0e02540368023805a0164069400d801a2b34368846480431c44002809100de03dc077821306d620bc078802106d6001404880f700de20bc56686d108c900861d28acd0da2013426c8a07081e11e4567814500020a84069401f959a1b442dc87c5106200ac2308a4507021a2c071880f1012178c352806a803b01dc0e088d100822b340cf802b015a0e042f185390d3a038a00bc08d00022b3a006c041159d002e566800980822b3a000c4d9006e00042648ada800300dc5698041159a1b4452280af15aa2b6c21180830912000437f400795b23b341f4807280032b5c002812f069e02bc56a893b00822b34005883100021c6c5228ad303c2007421588fd007223e4462884506ae07b41e28aa7002d00065698041159a1b446bc8001131e009463b858e8003399402180af1c9e35e428f8e15004600041e085d5000d000601b8ad7106201045668a45015e2b545698005012224ec1b58009074a2b6c26480830912000410987c30f9200845688ad90e3e02943ff8780800300dc56b8009074a2b6c04984c9000a04bc1a78e0106d602bc56a893b0122008c7328e8d15a60104566800b0da22914727851f1c2a000400483a5006e2b5c56d84c901061224002812f069e02bc56a80231cca3a34569800b1546010456686d1106229143d38717144619f4553803b0dba213c30a800d003e0374070814b00e1007e28a86b70f950006000804f0e6e213c4b286151cda007c56987a8803f007c10e802b0972016c03c8050803f2b5c002834f1d1a2b4c5518041159a1b444188a4504ba27fc553803b0fa2007c4b1854901ca029a012c04119fa156c0128d37089d010e0208cfd00c100ee566805d00860122010cad7000a02441e3836b15a6010456682130f861f245688079099e022c0ed81dd09020c0401089a6801300dc56b8005025e0d3c70080231d1a2b4c0058041159a1b444188a450832119456c8ecd0ed2385456d8edf0846024c1f48009000201f2006c96115b23b3456d8edf07d20032011cad7015e393c0028023069e04ba01bc08715a5002e00580988023288c5698aa31062010456686bb15a21f0c553828f08161c64032400b800a01040058acb15a62b3403480af15aa24ec4a6809f15a22b6c04e84890029002e00280b1129a2b5c04883c7106a002c73c80af15aa39ec4988011070224ec23e86f50e5224ac0208529013e2b4c5688acd0f860dac56d84c900762b6c264839b1cf2001456b812f06a60dac569804100ea0bb40af879100fe11ec02b8459039600da01dc30104a61ab2008c0b1015e2b54020809f15a62b4456687c30d322b6c1cd84e30dfd002e005800501622b5c04883c7050620d405e80af15aa24ec56d839b013a026c2448010807323f447c83de803b02bc0298041159a1d8c39888f9085500465698041159a1e5c0578a450e3610ac47f88f904921b52005c005016225347008ad701220f1c14180bd06d604bc74680af1c9e35e4569851f008233f45668e151cca027c5688d4d0a5a1f0c00582d90baa0c8401d80390ac22d9463b855b004a183c4c780230dba213c30a8adb1dbe132404b81370e6e25943688e6d00b61f4400e832715b23b3430f83e9002100e6058803909922b6a01cc03b015e0014058894d013e2b440208ad3159a1f0c56b8091078e20d41b58ad5127604bc56d839b013a122401c8ad300822b343e18a450da212e201cca450da20074212842f002a01542c9847915b201bc0a285cf07d6075c01c4055815e01045668301060a094c198806300a900ee05780b1013e2b440208ad3159a1f0c56a803b0d320e3c56d839b0c2e1bfa01dc0af000a02c44a6809f00822b5c04883c7106a0dac56a893b159a017c02685610ab2063c63b8e8d015e393c732851f1c2a35e47008ad10a5a010467e8d4d00160b642ea8321004a156c307898f00461b74427861515a62b545668adb1dbe0e6c26480970c2e34dc059800119d61cdc06d89651cda1f44193861f007623b44b6845f0f5214c201dc0810075017e5698041159a1b4402f409f95ae001404883c70cd6027c56d405f95a62b440208acd0f8620d40578ad515b6) (q (ReplayFast.packedGroup 3 0xe34006800f00422b4c56d800700020d9c2c0807b002600440048acd148a002c56887c3159e160c67e8ceb01b614b46bc8e010556353401982d91a6e00647278edf1d1a01dc001801b0f1a143c013898f0a4e0d844b680a111da11f4015400f801e0a8c00e40079af23804009802115a62b6c008800919fa003400f803d05b22b6467582ab0a1e009c4c7852700ee14a456680150032393c1c68edf1d1a2b3c69b8aa3000e004c56c8001000a1364046400795a235341b087c3154e14b406d80a1000e00c4476896d0036117c017804b075219fc2cf893311fe0112008cacf15b6004c56c838d000200140558025002e) (ReplayFast.packedGroup 1 0x569808915ae0004002817115b6000400387d900422b4c56d8007099200041b3801315b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008400400a000000400002000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008400400a000000400002000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008400400a000000400002000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 157, 178, 205, 207, 218, 230, 235, 251] 0x80008400400a000000400002000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
