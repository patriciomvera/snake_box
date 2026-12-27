import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd0d9a244)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0x129822)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021e43a869) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12b8a6)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf37c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xda1341680d)) (.fork (leaf 0x13a2444688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x120810)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e84c)) (leaf 0x1101df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb4d62234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13583a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18620c21803)) (.fork (leaf 0x19224444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11f80e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdbdb024a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x20238440861)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10d613266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x87)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a233c668cb)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214426849) (leaf 0x101dfc260)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1346614c0)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1941a825)) (.fork (leaf 0x14224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea5cd252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x138840)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762744d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x18624c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbe16c2784b)) (.fork (leaf 0x10f195) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1338b6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x124e42274)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c1380)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1368bc)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0d40e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xffdf83ee)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13365f4bc)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x10960b264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x11e23445883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf23e2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc758723e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12fe5827a)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x6704e)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf5de4258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021c437851) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x118e2a452)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x102dfe3fa)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xced96242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13f8ce)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c638a7)) (.fork (leaf 0xd219c32829) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd1d9c244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21d42a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x18622c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc2d7e23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c848)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f4768bd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13a844)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1bc3582f) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc9d8c240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x132e5e27c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da1b42682d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x19226444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc658523e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x107163) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdc5b124a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac32863)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf4de2258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x11d88a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x126e4648a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108a0f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x118629450)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x15e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd3f8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcdd94242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x134e624c2)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 33 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 29 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x140850))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x14224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1942a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11a804)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11de34270)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1b43284d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c268)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x12620c09803)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfb5ef25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc4581300)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12c828)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xde19c2782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de39c678c7)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11762726c)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x130830)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcbd9031e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x133e604be)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 37 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba15426845)) (.fork (leaf 0x1a62cc49883) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeedd63aa)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc35867) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x19623445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b43582d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x79072)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128e4a276)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021c434851) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1378be)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x122814)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd159b244)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xdedb624c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61bc3582b) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x110a1f)) (.fork (leaf 0x1021e434839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2444688b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x120890)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13e8cc)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21a432829) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1622b41882d)) (.fork (leaf 0x16228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11f637270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1b42682d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe0dba372)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1358ba)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12222408809)) (.fork (leaf 0x15226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf03de)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11f88e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x103163) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x142854))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb035e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613424)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4f01e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x10116f) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2444788b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1025fd260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcd593242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134e6227c)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb355f2bc)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1388c0)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21b43282d) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x11620c05803)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61ac3182b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c678c7)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x116e2626c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1005f93f0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61b435863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x20230440841)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13623445883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12f82e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc758730c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13065927a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43584d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdcdb2362)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023e440879)) (.fork (leaf 0x1422644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x128649276)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021c437831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13783e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1035ff260)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcf597242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13666527e)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xa213c2684b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf15db256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c6786f)) (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ba354668c5)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xca58d240)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13365f27c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x102169) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x108e0a264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139842)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xe21bc3584f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12f65727a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b1360)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239434865)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10de14426)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b846)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021c437869) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c678cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214426811) (leaf 0x102dfe260)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xce595242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13f84e)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21a432829) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x123896)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x620bc1682b)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x106e06262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12a824)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xb4561234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635270)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1ed)) (.fork (leaf 0xda1942682d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c436)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14620c11803)) (.fork (leaf 0x15224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc4d82302)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d653278)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdb5af24a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0x10817b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c8a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1308b0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x121812)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13466127c)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b43584b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19426845)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c416)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1021e43b839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3ac678af)) (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf24e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13165b27a)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 7 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b3364)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf75e725a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021c428831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a62d26e)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x103e00260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122894)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7a78ececb17393c6e7658b9a9d4b3a9455c4f199d4a2ada78bcea515693c567528ab29e273a945584ead9d5a2aaa788cead15513c3e7568aa69e1b3ab45524f0b9d5a2a8a758ceb115193c267588a8a9e0f3ac45444f059d622a1a781ceb115093c067638a7c9dff3abc5134efd9d5e289277dceaf14453be67578a209def3aec5024eb59d6a27d277aceb513e53ade75b89e69d573adc4f24ec193ae3b0475589c89de73b044e24ef191621af2777c8ad0a4d3bb6457813a9dd722bc0304ee9915e017a773c79b12ee1e7a772c8951dc71ae44044ee1916602841d980e49dbf225443a4edd8e961f343cc4edb861e39f276cc5cf0c4d3b5e45c845f1dab09841644ed39b5a39f2768c0e911653b3e5db8bb91d9b1aec13188b89d972e5c7458b989b0722cc0728d8301d53b2602d88b89c4322dc1558d8d05653a9e181834904a60d02750c9fd13fe3a8e292809111753ac65408e8915053ab654f85d715413aa6547890715213a965568e91155d3ace2a988b49d8b29b453588ff14813afe52a80df14ad3b1e7638a6714aa295c75c8ec71d7a3abc5338ebf142e289c51c8ec71d5e3aec5338ebf14d229345278a41146a28947628a149d7328ac47e8a2c9d7f295c52a8a0d11e6283a763cec71d7e3abc5148ebd14363ae45058eb513f63acc7528ea91d5a3ac47518ea11aba356c4c54ea19d422662751cea3134d3ac675889b09d5b3ab44df4ea99d52273a752cea513bd3ace75989ec9d7f3abc75e8ebb1d6a3adc51e8a3f145628b45138a17143228345078a0713ea279c75f8eab1d4e271c4e489c3136e38844da4ebf93ae27444e980e31d7d3b1e7578ebd1d7629445298a411d8628e45138a191d8b28144fe88eb13fd3b0e5208a2b11f228b2760cec113663a144da4ec19d4e26da75fc59511653abe50e8e8f143d3af675d8eb914113aee75d8ebd1d5e3aac75389d913b6274c4e389c9138626dc70f89b49d7b3adc4f44ebb9d6a27da75cceb91d6e3acc4f54eb99d6a27e275bc9e11d1a278a75ac9ef1d0e27c2759cea51d5e2772752cea91d4a2732754cead1d5226f2756ceb11d5a26ba758ceb11d66356c6ac89889d673a844cb4eb19d462692757cea51d56272a752cea91d4a26ea754cead1d5226b2756cead1d5e35646ab89869d5f3a844ca4ead9d46268a755cea51d4e26e2752cea91d4a26aa754cea91d56355c6aa89849d573a844c94ea99d462682753cea513523a9c7548d531aa22602754cea1131d3a9e751899c9d4b3a947538d551aa6260a753cea113213a964cf8ea3915e266a750c8ab13193a7e004893f00153a76004893d00153a6e004893b00153a66004893900153a5e004893100153a56004891b00153a4e00288d9000d3a4600288d7000d3a3e00288d5000d3a3600288d3000d3a2e00088d100053a2600088cf00053a1e00088cd00053a1600088cb00053a0e45888ad11893a0645788ab118539fe45688b1118139f645588af117d39ee452800a9cf322840054e77913e002a73ac86d001539ce435800a9ce321a40054e6f8fda002a736c7eb001539ae3f4800a9cd31f9c0054e678fca002a732c7e30015398e36780069cc31b340034e5f8d96001a72ec6c9000d396e36380069cb31b140034e578d86001a72ac6c1000d394e34780029ca317740034e4f8bb6001a726c5d9000d392e2e480029c93171c0014e478a7e001a722c53d000d390e29d80069c8314e40034e3f8a6e001a71ec535000d38ee28e80029c73146c0014e378a32000a71ac517000d38ce28a80069c63144c0034e2f8a22001a716c50f000d38ae28680069c53142c0034e278a12001a712c507000d388e26e80029c43136c0014e1f89b2000a70ec00709ae001270dc00709aa001270cc00709a6001270bc00709a2001270ac007099e0012709c007099a0012708c00309960002707c00309920002706c003098e0002705c003098a0002704c00309860002703c00309820002702c009097e002a701c009097a002a700c4b9001137fe25b80089bfb12d40044dfb896600226fcc4a3001137de25080089beb127c0044df3893a00226f8c47f001137be23e80089bdb11ec0044deb88f200226f4c4770011379e1df80089bcb09dc0024de384ea00126f0c2730009377e13880049bbb09bc0024ddb84da00126ecc26b0009375e13480049bab099c0024dd384ca00126e8c2350001373e11980009b9b08c40004dcb845e00026e4c22d0001371e11580089b8b08a40044dc382a200126e0c14f000936fe0a680049b7b052c0024dbb829200126dcc147000936de0a280049b6b050c0024db3828200126d8c13f000936be08880009b5b043c0004dab821a00026d4c0b70009369e05a80049b4b02cc0024da3816200126d0c0af0009367e05680049b3b02ac0024d9b815200126ccc0a70009365e05280049b2b01f40004d9380f200126c8c0770009363e03a80049b1b01cc0024d8b80e200126c4c06f0009361e03680049b0b01ac0024d8380d200126c0c067000935fe01580009afb00a40004d7b804e00026bcc025000135de0028023000d35d60028021000d35ce002801f000d35c6002801d000d35be002801b000d35b60028019000d35ae0008017000535a600080150005359e00080130005359600080110005358e000800f00053586000800d0005) (ReplayFast.packedGroup 6 0x92c24683e29d7f1dcc3b788c89d87091c20183e49d5f119c0ac84369d7b17ac2f88e7e9d771a2445a4ec7859e22e277ec6010c0639fa77fce8509bd3ac62fe85f51cfd3ab63a0873d1cfd3a961a58347118d3aa660682ef181d425e84b8ea91d4a3ab47848a9d1d623bfc77e8ec71d763af47578a7d14d629fc5158ec31d7e28b4536856513fd3afe5028a191d7e28b45158a6d14d6283450780dd0b1222ca75fca27142a289451d8a4d1d7e298a77ecefd146a3c047628a489dff3c047628eff149a29947638a7e9d53421c563509795b22b5c84b8ea91591425e7848a991e223c6475bd08715893c267848eb71d6a299484b8eff149d3ade53d8eb514be295452b8a7914da24045354eb5a12e292c5248ec321333bec51850979df63bf451b4efb9df6425c84c8eb51d6e425476050999d42280a84bd0811425425684a88b313a6140c4e8509593a23fd44e9509397123a545c55091978a3a4c5e3508f97a61bcc5ea508da11a22cc64c83b9192d423664b8f951931422e67e8ffd19fd3dfe7bf88bc9def34fc74e8d40a113351c74f8d489dff3bf451d8eff21023af450b4efd9dfa42247508ef6a113420450a5087957622d43028abca10b022c3d788baa1073d7473f86e50f313d3e1e18f4ea10328340518a0ea0ff29ac53685c10b763a0a83ec4ef1156010a83dc08500fd41e645d8303047a0cb283bc8bb054e0a9419650759d0641ce7478e80a0e3096c1488236a0df22f439f9032a0db1bac7b7506b9d160a0411f8236a0d320c44bc882ca0cf20844084fd187260e247e88582a0cb1d1c290851ea0c7162c2c1506185fa1c9c45b505f8c46393471a8e82a0bb22ec82d897d0ec9416e3ae88ba9c9b187c7268622a0b30bfc17a8e80a0af22dc22a8e20a0ab22dc01d82ff0559414e24c904d20a336d4827c0991d014136098900aa097317462f8faf0f0222ea824c1af02ed411e45e887512fa21e276dc30d1db541166cb8d9b039d410e416895f1065410634285a2a07f22f444a88749baf0ce46eb833ea07b22e41d98057059140ee33188b4a07322cc2d28e3f206f16bc7415023916e07dc0fc81fd1d020bc481188c6a06b06dc0dc8e7ca067221c43d503188761114463502f87221ec42c2502d91da074a815c159024206640bf502983f204840ea5027807a036a812c13703d5408e45b843b05e60aca810c1b900fd407e37386ed1cfd407622183c907c5406e20184051d01406621e8447118d405e45c82cf05a623947ca88b2a02b1cb43998e82a02722ec35287ab0e7e221c806501191761d8c4b487649c7f22cc2d28e3f0b45403e79282aca01b1d7c45d500b83f207ca6dac1eb03e236d4804c1fb1d01401e2de85bf1191401640c88151026205c74185b70b722322801cce310363392800c77d0f063a0a7ffc1cf11d2074a7fec451109222da7fdc1231ed13fe6202812307cd3fde3e387d311913fd602e850511713fce12c835506753fc62e185c511913fbe290857e9fdb36cc7404f5d8eaa3d727f5c8b50bd2193c3304fe98db639fa7f2c7531fc93f9e692849b1a4d3f9636d879a9fb322d433a8fd89fc7151c3d14fe18a961d543cd4f7f9a3a347c7bf888d11753f7e45a86830c9619927eec6750cc13f6e36e882c9fb322d42f185451faf1a143314fd58d3a3f4e24683249fa3148c45d4fcf859a22e27d9c7d71f653f365798b089f972cf40ff8b3e9f9316c42d98f929f8f1f543d14fc58b1a165c2c24fb98ba63ee27e1c0ed11653f0645a85e30cd13efe3b388ba9f7b1ae44328f669f3b1ecc7ce4fbb8906074a7dcc8971f6f202c4b6880e9f6b17a42e685ca9f671a344544fb19a1a3a646874fa18f663e827d7cc5d069e317a7d6cce319ca20844118e829f5703bc4594fa9916623bc0744fa7986231127d2cca51d2e329a7d1c85f10693e666948f989f431b4c7b74f9f916a15443324f9d8aa21b4c3ce4f9b9172119c1664e9b9d3634ca7ccce9b1a613e167c288ba9f2f205440988c89f2b1f741da88b89f27224c44788c89f231d4c7bc4f8f8cea15142c04f8d91261a2c4544f8b8bde20c27c4c5410a3d3e1e2a8879e9f0b0ca4490832a9f07178c33e862d0c4d3e06671840719c93dfe68e848f1a3d3df638d89470e313a6e6968e9b1a5d3dee36d87530d261a427bbc7b30a8e1f647bb4f75916614047ba4f798ca2193c73f4f778dbe1e727b8c7511ee13dd645986850a8a168a7b9c5e710693dc63a78e7e9edf151c3ea879c9edb187c4ab86209ed71c8439188c89ed30f9449083e69ecf22e438989710e213d9633a8f529ec722d42f786669e733ce445d4f618e961f343d04f5f8d0a198a7aec7531cfd3d6e36a882e9eb322e47ab892505993d5e16888b89eab1a643814f538f6615442bf4f5184fe09e473e4f4f87c60fa46de84031d013cde1458f369e9b222c43b4f4b8ba2187a7a4c34d06923a027a3ce9f10c2224c4544f45917a22044478f409e871c544b687189e8321e445e4f3f8e4a1c7c7414f3d8f8a1f3c4644f3b8f5a1e944644f399cba1d8c3ba8e829e6f0a0c73e4f358ba2172a799c62912aa188a798c0f301ea3a02797c7370e7639fa796c1f5121a07c2795c7171171397645d875f1cba1d8a794c8250c4d3c9e1d783bb0e6a1e7a792c2d705ba3a02791cd4f1abd3b2e7658ba29e433b2c5d04f1f9d96)) (q (ReplayFast.packedGroup 6 0x2c4459251c196262c9a84bd097160146fe84b8afe9df7296c7894f099e123bec5194f09945e291a791cd371e453c1e69a8f229e2334dc69d4f199a6a34ea8ded1bd15d13ade8de8ae6a12f46f484b8aea9e2b3c5456851bda37a3adc78c8f111e0e3c2454d51bd9e2a2b528ddcf1515a53c8e69c8f229d3734ac74d4f7f9a363dfa8dccd191efd438668b90e09f6333ec7d851b799f23ec2779ccf71de546d667a8ef2a11b46cc65a4eab992a3aaa77acc931de93e966488fa5211a327a7d2cfa5195946ce8d891b31916423464d51b39f4a32a28d8cc75235f31848d6cc4b235730dc8d4cc27234f30448d2cbfb2347423c5f24f0597663c12767cbb51e093c365d88f0c9e1f2ebc787509197563c5a847cf1b211e42445d48ecf177542468488bc8a11f423c5eb4ecb96ee3b2a8d0cb791d953c865ba8f20a16b2dcc7904f1f96e23c7a849cb6d1e393c6e8cf8f1b21262dac85a8b7ea127424c5c6519f96aa46765a0919b9656466658b9197960e42565788f0395ba3c2e8438aca9e2729c48405087a116421c7898f0b152629bc7815087a10e2afa845ca591def28bc5214ef993863be2844c9c11df13c8e79190891dee3512844d0891a993c8e791908b1dee350a845d0891a953ec67d88d0b2116340a7d8cfb11a253bce7798d0921163402779cfb11a213aae755908d19453aae7d28cb09deb3bd48468ca09deb3e946574ea19d42423464e4ea19f4a32aa782cf051d423b3c5e14ea1a1222f42782d08f17bd3c367868f051d9e2f02782d091179d3c368478bdc9e1f3c3c7868ecf177d3c368488bcc9e1f423c5ed4f179e2e3c3c7678bbc9e1f42445e54f17a11e2f62765cecb1e2e42d45c34f17a1262e52790cf211e2e42d45c24f17a1262e4a78fcf1f1e2e42d45c14f17a1262e4278ecf1d1e2e42d45c04f17a1262e3a78acf151e2e3c1c54b8f0e9e2b421c5615081a1023c547868f05152942068438ac09df33be48408ea11dea3aac77990949f2b3e541dc88b2a0433a1c04d9020a32b3a240b08133022542be62e8c5f209642ba833c6af20cd464e74586e50d6a1a428c8ce9d114d463e45a8685215141c67459070a31b3a241e3811d0225462e74380bb013601fa8c4d0a9116941967439064a05b07e4090902d2051412601d9048a30f3a1c04f807ea00b3a1c8104ffb880a3fea819d0331179402e096900aa00f204c40a900720093fbe2a48fee9f673a7c7d94fbd9f7a22e27bdce8b1ef53e267438f88a30b19d445a4f8d9d3e3e328c1c28504fa0a3476e88b89e6b3a2479a518188c63a7c1d684a7097545fe1a188f1067941f683e88b6a2fb16044a48586a2f71e6c4a987a0a2f30e3c74e8445094a12c28bbcddb1bc60f928bace91080a04bc0cc812302a545ce0bd890302f93ea67d48fc29efb3df445c51718cc622d28b7ce8f017145b619288baa2d73a2c34851699d3221ba8b3c7111171459674e84b0a2c7199445a51618cc222d28afc765117545763b088ba9e8f1f4c7a34eed8bae3bb28adce8b046d45663b188baa2af1c2445b51558e0e22da7a1cf431171454e38988b8a2a31c5445c514f9d12044a8a6c3231175452e19388baa2930ca445d5147865a22ea8a2ce970781450e19588baa2833a442ef513f9d0e01fa89ec2ab116d44ee742802ca2730aa445b51379d22054a89ace99090144ce746807aa2633a242e5512f859622e2896c2b3116d44ae15888b6a2530ab445b51278e0222da892c703116d448e74e88a6a2430b4c45c511f859222e288ec8791179446e74f88a8a23321d445e51178cce22d288ac87b1179444e43b88bca223039c459510f81ca22ca886c5a71165442e743851ea21316a445951078b4622ca75cc5a511653ad633188b4a133197c45a50df9d3e12ea783cf0721be29d47628a6b14da29dc2da8a5714b6291484c8a2b1d6628b286fd0df1d6a295c52a8eb91d6a295486f91072132291c5178ef921023a8477a8eab212a3bcc4e088df13853ae65208a451d724262883ca2b018228b2882c8b50cc225743325103916a19d47f551018f5e154477350ff85220a6473e50fd917a225c3259046a1f703240638e7c9f1f13ac7c750f98f3225cc3cf50f79166088c02a80e4a1eb2bb43198aeea1e70f2c73e50f181d622ca877ce850dae13fc26f50ed8c563b62875cf331c9a18bc74150e98ef21dfc46450e791720b2416682551b223a02872c85b21c720c44ba882aa12b42544ea4eb59d6a297a7bfcf7f1a4543867bf8d20a1bf3ad45304ea19d422802840d081142143760ae815f1db5436e4288830a1b322dc01d8d930559408e0fd81f9116e3a04123902305653b06142828904f63b0441550d78142088c0f550d58e0a22da869c1d112120752868c46b08b2231a867c6a50ecd4336682885d1a0d432e0928dc303a5432660682df181d41ee743830b20f5431e59e8655167d431662e877718bd430e75d83b92183168407350bf9b063a0285ec8b70556376c15650bb8de60a4c3cd50b98c8206bc74190b79d263a0285acb7d1d762dea859cb4916962cf459f8b3112322ca2858cc0d0e4e303a857c77b119142b615788b6a1571a1432f50a98abe197a853c46910ce22e2852c8b70566237415750a384960c92850c8bb1e92427e45d830107120cb284ecf5d1dcd426e42f901f10553b0642f88b89e03) (ReplayFast.packedGroup 6 0x422677e882aa12f1b4436b8e7e9d7b211c75e51bf9df246fc84b92d715b5425e75b90969df32a3c0948a90a5674acc77c84ef21114ace45b908900823be2958d2b1256622ea98dcc8925da321a98ccd3d1e454c5e2ac852f22154c562ae84fb24b94c4e87a8ac8a62300c4221930f824e05e2986c04d005e44ea917c199245d4c2e73f8eb12613157427d8efea60f09641a4917ea60b1a4c356916a9cb7396c4075303871a0e02980c05725ff00c489d52fda21a389c88352fb8b6216cc46452f992923efa97bc8b31d0613dc81c52f5805e012c89d528f889e049c91283e3006a4a3a8abc8b722aa455c2778ffd02f14ab61d388b910be4ab2979c8471ee54bc612092ef84ba456a976d2ed0f860e7445b52ed8f8222ea975c0352275396e72d8808a5d3370474052a7985a310c62a92a6a55f4abc8ab52e785ca3a02972c62b1d054b8e66e91eb254a4b866758ced1f02334c66b52df8d2a45aa962c08d25894b76226848722c9420661e8ec598a2319a784cf091d8a420296dcc1725b32fac60052d795da068457752d598ba0d6c62f52d39d0a39f2728c5cf101e394431352d1998e335a967c8b3259b028488752cb95da190457752c9962a2c72963d2ab0c3d4b1609381cca00331748008c5e9c7b390471e9158a587049c1f352c1908e20b295fcfbf1c8a403295ec69922d54aee14a828f1cf94ae604a916ea56f22e48a8896b1e554ad6576863915dd4ace5d28251174d4ac65d29205174d4a8e20092a2a54f477490191df18fe478477a92a6a55f25148aa52ad91723e541d59151255714044595131a26239fa82fcc5518d538a670b8e131c52417a918c05924614aa641d884511913af675e882ca54f479465e92a51996336c67552a5a36e46d474d90e11e323e6478352a387fe231a950c5e10bca39fa94fcb1d16614a7645c84f910be3caa94dc5011f794a662748e7ea52f138c77f5295916616b4296910ca52714c4885529188ae10da93cc67524f14a3e11f8e7ca51b435c944928b8bae2022944c4990272435a7e8c3910b5a3f42943c0c3018a39f2942d205049a22ea941c7a90f6e3e5a940c6a1232549fe45b8449007a44f293ec1ef121607c293dce7f24ce3bfa93cc5e30cd549de0bd8905030149d645d82490692451a939c65124be49747bc4f898bf64262831c52120c63e22938d09912b2458a937c449024e49bc0af8178a4df1124093823f24ca05e2936c4e71dfd49ae10b9162a4d307e40969242a4cf17dc2f98e7ea4cb057473e4fd59faa22ea931c3ab017e0e02930d16722a2395c82f525f8bda17a473f525d89d23bfa92dcebb0146441a802c30f0186401292cc11b02aa453a92bc5f910be20aa92ad129123e44aa929c1fb013207ba90ed0fb2439494634d916aa49f126c88c524d9cfa40d48ca524b902e206474152499d76458a6dec8bb04960f8c1f48dbd2141491e0ce803b22e549164769142a48707cc47a81f4a483123c889523f8bde210441a5211850a0314908523d8d3e464a879c3c921e548ee10f8225118d48e645d9229244202247c25237824e113c1258f0112660f8291ac67f0cda45c2919c23d22b548c601880c502ae44ea917c12302fd48b645b8035243548ae120915aa45306640ce8f48a44f056c84c5225889e049c911c177121e05e2910c199033a3a0290fc08d22d948761d58380a43722dc125844f227941a62f7884720d1401604f80832009486610b8fdea42f00ec0ce817ca42b084c08d8178a42722f44439112a42300cc0b1913aa41f155c885520d85360a7473e520b8d6645aa904c6f10f31481e90387b1073a22ea903c7b5116d481612786a7116d480e6358c6d1f5e31446198c3ca403090412191ff91761eac80651fd916a178c3389116a3f722d42fb8563213147e63098607222d465e6618cd49d4332dc6468ea0a333318c63b519b9872314a8cecc391899467e6098c28a11f423c5fe4f1d97ce2ff2848cbe71805424e84990909e372d0c5ab4f1796862d7284acb19165946a658c8b329e073c0c5845087a10e2b928d5cacd15c946ce8438adea3632b3456f508da11a46c48d98cb8a11b423466251b1a35e3a848d88c8ea35f46b48d78c78a35b469c8d68c64a34f469c8d58c4ea34f469c8d48c3aa34f46948d38c2aa34b468c8d28c14a347423c8d18bfea11f423c84a8f171e362eb2847d08f17d1425684a8f1d233e2dba84ad095233a2d6284ad09523362d1284ad09523322cba84ad095232e2c6a84acf03212a2c2a781cf0b1e062bd2785d0871e162b82843cf13210e2b3a7a8cd631ac23a1402b8f51005947de7ca87dea0eb0bfc394872b05ea41d285cc639034e42e28fac8b50bee1a142ad865e9f6b3a243278fb4a3e7228c3f051f191461afa8f7c3bd00c947b623a83d49eff12b409e4ef7895a018a845c4ab082d3bee25580449e133c2477d50819e12296c840908b14e53c4e7848f131dee29727d8cfb11efd46e67d891b8a36f46dc8dc51eb99c233c28f4ccdf19e1479e6708ceea3cb337c67751e3997e33428f0ccbf199d477e6418eaaa3bb316c63851db98b231c28eccc5b18dd475e62c8c6ea3ab30c462351d39812307a8e8cc0b183d473e6058c20a39b3c145f94ecf9d9e2fca765cb631d95472e5b28ecaa3432d948d051c996762d328e3cb391699471659d8b4ea387))) (q (q (ReplayFast.packedGroup 6 0x19d4a2954619aea35b4804809524f950b613e942d2175517e07f85b5116551766d18da903a136966cf8da503a1516e2c189410b094b9631792e4a29b481c3d787b31176453412588b6a57335d46b98d6d20124ae2a2cca6d14d603fc99f88b2a8af1ba43ea8798a887367ca215455916a085ca29ceb512ca4582830cc0d20c2303aa28c69f22d5513e6078c0d05d20be4a26c8b9216222daa25cc0d125a303a830d06105da22e28ccd1991d4151263778efca88f22d475a91611d7625940f85445a79e3fa63708fe8a88736940e7515191721f542809150a88322cc3ea9106a87f1804415543d8faa50ee3d787a2a8730604470817ea86f22d484c894d222d3b8e42c8ee29d63216c758882aa86b0a5c14488b90db222daa19cde11d0136860e68da103a550c65988b46a85f123404681d6a79b15549e64f619dba253c7b0542d8f5622daa15c037033a060aa14c7a1129e1e62a13c7cd11714ae679892b8a01307e480454258e921d3473f4f4f891a09247a7532d8f561cfc9968fe51cfd508e925880ea84322e476389231f9d48ae12d83032455507e44a9032a6571cfc995541d89fe17942728efea8371ecc2758580a8331cfc3d7879aa04b126481254178236060a7afcf5f11694f569ea8798a82b22dc856891d2251504e45b8441201d428e90387b30f5e22dc85188baa82306a40d688c6a81f027489f53d988223a0441093d8a81b42f486c8e80a817481c3cf5409a6e2332aa03c0a127e1501612a8342a8073f943cd86e11ef150060469012a7ff091474053fd923a45229fdc5231d054fe62b185611cfd4fde0468ea323fd4fd688788f722214fce3198f32a7e30cfc491833c9fdb05fc9b28feca7df1b949bc53ed916a497c7ee53eb80b63e6a9f4cecd04c24f9e408895510154f96050833ea7c701447d453e1814222ca9edc44927b54f7e7e78f57214e3b3440453dd9d1a0d5474053db807a05e2807c8b704fa403a9ecce8d1d054f5e35b916aa7ab1bac8414fbd8f9a3ef29e9c1f311de07ba9e8c21303994f3e2a893cd8f661e6a9e2c6db24a148263cc920927894f2e0d481ad1d494f2642d93c2a78f1bc49e2c6ef1ef14f0e36f92f2a783211c41a53bf843607329dbcebb0d024eda9dec8651dc94eee2f18f5ea77339fc35b86db22d547f68fe88b4a76f02840f553b5a4ce42629d9cdb71d013d962758f64a75f085c9d753b19b1e36240be4f7b8d523dea8fec68123f94ebe08d9364a75b028488853ab811645229d4ced11b32443a9d3d39f1b06375c74053a597ee22e460b8c1921622f8c78e53a38ab24a4a9d0c89722314e7e45980f3012e43c29cec43925214e6e5768aef034e06bc7405399876641e60508338a48b0c0c11e924520f140de2d69036a72f22dc1258441227936e60bc8db902f54e5636993938f661e729c8c1cd1b7607429c7c8b7048a44b29c6c5011d714e2e07b80f9118d48ce181825f24654e263749378a70f11047805385848e0f829c1cda51b3e072a9c0c55b0bda4dfe27e925ca6fb3aec34081f2a6f722ec9bd914ca68b22ec0469345091a4dee497916ca6f31f542af87989ebf157c7af53779d223a0a942d285116d4a9e902909722d54be645d92f922b94b8e45a85512209433686692e2a637433498d8cb3183a30bc60b92a6a54b4334952508da63632cc77c92b32562423466a51dfa636477a750ccb326363a829bacef919664c6c95992b1211a33627d2d31b1f4946ee77c91baa1274ac48494f0fa5623c3a786d2b11e19473695891cc9d6f3be475b4f159df23c52843d2b31df2421a8decef92379468e77c92b12566468a847d2b31df24ac484751a7a5664ac477c91a6a34b4acc77c92b1234a30a28d9d2b31df246ca781cef925663c0a785cef925663c2a789cef925663c4a784cef925663c228e1d1bf238547068df91c0a36f43348db4fb1a19a3ec28dcd0cd23713bce8668ef2a36b43348da51e39966478a8f0ccb323c13bd698d8ef49d574c6c6428eaaa6e732cc65d5371996632f29b7c5490a9a39fa902d20504a222ea9b6c49508ba0ec411384a721bd4dae09b914ea6d315643aa8798a6cf39f476d825f06714d960bc8d8b02fd4d8e45d824b07120c048b650aba15622d29b0c8bb1cfe4d3434c900ca6bf150c2fe926ca6bb3f2c5a4535b906e20f446453599166385c27a9038a6af1e1488a53559d06492c357880ca6a71a142fc866aa6a31ad495e534fa2ba259c8ac534d8e8a1d1c73f534b916602fc8785349807a084c9124f8591760c047a48f84a633303483a8c0e9d9f22e4280886522cd46861a88357118d3c86958931b196643345948fcb212a2d1c78b8b611e4246847868ecf17de474c6028fa71836475c61791df1882478462a91e518d646dc63f8e9b1dea4c6465e8f991996438466d8ceb23694d1e14082871cf94d1645d808d091a45329a1c8bd0c96226488c4e299172217c714929ca68322ec1c68f84a67f29b42da8a6aa67b22ec61a8faf21014cee24c813903d94ce69258fb69fbf22d432588b51fbe1a0c4ac865ea66f44a499ac2d905b6231a999c7cd0f454cc6792825722414cbe046808f20194cb6370932b8f561e6a994c087264f07ec0ea52c5891a4b12992c8b51d6a445c2ad8f78a6474324600932197c22faa98fcc17183243245f08f1ca63b3a6c8708f992631) (ReplayFast.packedGroup 6 0x27c19c503b9e4a081499a505b824e05740e68ea320b602149154e7b9cf640ea82dc8bb20b625ec8ae5587824a073a789cf131e124cfc52b5585916e139c37087b322a93efe45d87ab1f7d560e33a8eb4a62b1b8498a558189ce4552abfc80d12de203aabecd891b2242b2abdc8bb04964d12abcc2471d8624241f455778b0a160ca2d8041042e05e2a5fc385297d4dde1aa877d26ed55d601b8d8502ed55ce27f9570a0f3126483c55718a9e49b2ab7c26109324e62ab6c8b50ce64412ab5cc0d20b2303aab4c0a12359559e78f8b4716b5528660694a1181d55966c78d852221558e759920706d63b9aab0c3031cf9557e92b88b4aabb04ac0f7555b8bae20328d6d1ad067155667fd9306a35b24bc19d5411a82245ca959d33d28c94c1e7a49307067e025c74052b1823a0f8a77cd16d1b46451a7d2d1bd1f4a3be495892b3235a31f278fd1bd1e3d3a868de8ea0a12746f484950b5a37a42d28e5d1bd23953b2e8de8ecaa34746f48d1508fa37a423a8d2d1bd2349555e246812707c224cc1f154c7912e531aaaac30106720cf41d48ea4aaa70dcc1bc8338a87b151ca1e55518a8e1ecc3d1554f8932026419e5377a6ee3a02aa6c5f90d0a188aaa5c25322b53dbe90386e91edd4a9642c8832a3d743cc22084369b6336cc6d8817ea19b334c7828cdb219a47ac66392a51982400c67555498192015489d554791721f549305545860e1d0c45d5543916a17cc8c7554183ca077c8694d9d8686367419c553f8f7a13ac2bf553d86020c1c7734f4d917a1cfc7a6553b917a1d2c88c5539824a10141f352c9a18a3122863cb492166431c9645537891a0732a9ad20707220e6c3cd873f117554ce27d94fca8eb13e4a3a55318a021a14726552f981a1cac607552d8dd613fc8b351fd8c8a47f2a95cce719d2400c6609196a9ff338c672882329fd3aa66068c0f1d524b9aa94c66d0cee2322a93d2070f5649fa9fdd3fb1175549604380daaa4707e40e9552183a6073c10b8ea30afd3ce62989106a7f74fec79c54e5916a192ca7252b9810e4ae2a61c8bb0ee2530aa8fc1fd03ee231aa8ec0951f55546e0fc813127a5546645c912111ca3b1aa8bc83910a620d280acc0d202a303aa8ac8b908da016c88f55138dbe4caaa35cffd089e51ac41655118ac23bf2a87c85b083220c2a86cf25116d542e45e94c52231542692181f920a1541e05083ab067154162db85bd1f5946f65b4821716cd478e8f191bd2a062b8a8ded1bd15f5540e5768aef122a2b6aa80cc2518460c1c3a188baa9ff338c9ec8ce4a9fb153493654fb8922221c8a44dc7839a371c0e754f984920f82a7bc491223953d60db83cf26d553ce45a94f18bf250daa77c08d042653b60e694eb922e072aa74c03f04260602a73cd851b020602a72c8b50d0217ec84c54e3916e110411f913ca52f1b8494b54e18dbe216c41f8834a9bf057c98054dd8aae156c73f54db9172016c1d7911ea9b3067c0cd88c69b371484885545d9d0240240458da59b4a51746cd916ea9af20cc4ad882aa9ab22cc1d58d82a9a722dc1c4824b1c41534656491ab15ee2be496b8adb2361533e34c8ead22d54a4621e9290a99b151433554cb98ce31a48628c492339532642f8f729edb216c7b64ff58a063fd44594efb9df60332a63c5d510b62022a59ceff24da52caa62c3070e7e22eaa61c6a325f1530680f941ca97f0e3c46354bda69a5142a5dcce71de552e60e988ed03a952de3a587d10f3152d645d914311da451aa59c041116d471624881cca39347248e28b3d167e2cd448c8b28a9631eac39f87a29c871604721857e9e1f35946b58edb04b60e9c19c5337981a303c8648731116d40c645b9031266d4dc64598edb0756375c85f4d8b87ca05fc0bc8d8b20353aae7559370a3c33aac8f04f1f9e3e3c3a75bceb715f5478e8de8afca6e34dc48f14f05a6e233328d7cfa518c631f2750cea125624acc77c91ae9e1b3c349588f0517e952be7868bf0a6e73c345f74fa59f4a4dca77acc811de94f7e7d788bb200218fc31d90ae9eb33d649ef54ad9c16381c3788eb0a50b384480f92a7250a45aaa55c85b25e548ae87f8e7d21e648aaa4bc3a71f2a0ecca4b88b2a5e30a3c18492f0a43f22ec246921ea62b179498a53599c2a4d62980c0bd26014d463689350a9531b7495e54a7a40a1fd4093849107c53f5634c8fd4a94b1d3c9055235a46a22d2a51c8bd110e21daa42c29129094d7e371935ea0c30154830523385060f3491953a38e9a4e8aa50c72920b21cac9bb549f8ea64f129ecc41327b152761e48303048241c29a7d34f11754b761cc92dca9370f14186825f20d549c693888b4a4ab495445b523d8e7a48f2777cea31ddd46ae8dd91aaa9330c0c1a254978f5e151c3cf54959166025487854938de21bbc73f5491912a4452a47cdeb118d52363239112a91713942c05489824e072aa43c6a5116d52161e692eea90731fc77a5481a03e22e2a3fc85b1c9951f62299164a8f7221c88a547989d613b489e535f89f64d7aa3bd335225951d63178624a8e7138477f5471875e0e02a37c8b321e2238c7e151dfa3be4782a36cbe317d551ae36f88b6a0c302f40ab92fea89f513c83088c69e073c2c7818fcd25ae2b6a7d5c8b321e223947d54d9b9b2e366c0e8546990b248faa33cc6728cb4dcc63d8fa4a8c7)) (q (ReplayFast.packedGroup 6 0x56140fb917d2c3e3a7c737960aac3f17e44638e972c161a1c8b8561d87ca587424d9114ac3b120c24488b72c220754ad683a91bfa00ec8568d9303055856a0c86ef0de220a47bc91609d2b3fd47d4560589221944327958d0c9606ec20c842910b6119c88a88b909364d4477e8f792c0a49b442384fd1166435c050818724fa071c0bf561b90b620fc2fc8834a76712448895613a9460f8a6fec1fb116e4024aec8de31bb242b419d8343006a077c8a78edaaaab44b47108de3201156b60fb88b7297e38848115611838e45c4a23868527c1371e2fc92a11d4606ecb0788bd2c2e1944327901f024e108420c842710b60f8c1f581cf039a371c44389371bf207ec10a8835222a58448b887f909361a1433e86872b5a223c459935b0bae077c1d5880d1d9a0cecaaa877b25f14a860dd88bd0c96585c328864f203e109c93f81270842106421492a11bfa109c20c92a1037622f4b0b81270842221c88a849b0bf2584c24694d307d6378c80481cf2b5a022c9d95613917a216c328864f203e17e441a87f9110e109c93f961325f21ee473b960b0d0e3ad26fec3e507c645dc24885f91bfa586c1078e95116e216c88a8835093656142bf92ed0f721efc710961502fe20ec7c9561b884e49fc20c961aa2d30fc49295585808218540bc4dfd916e1064213842910b638046fe8e6120a2388401d8d93106a4bb48b986150afd582e2fc960b26b5586e241961aac33083c0cd817eac3722dca5f913d00821ebc2bf5617916e049c2108419084e22e423191050376585c751961b07d6073c0e68dc71bf20854a3b5617917a109c2108419117244140dd864b0852118c93f88b7024e216c95082dd05be0b5cb0b88bd11720b5c16e900905be0b6415b81bb084210642fc9497024e40cc449888f0936586420c88b90bf210a4231812710b6122424684832b0a3a5410796130f721efc9ad8f97119245a40d5863102fd58661f595ad288e36dc8228f24ac2f0f941f18df70922122499a91151d2a083c449888f093658540c1817f008215fc3dc87bf2552232440e9616ac3722dc24484832c36120c24482d92c324cd2b0dd12d070a52fcb0cd51f041e434ab0bc63122d158566e28dc120a1584e443857f2c1240347298e231ef1584645b845d203652fc710560f917a049c21084192c0d58362fc883f0daa3e8ab05c67d1d69582644388350ff24032b03c895222a40cc24883e2ac0b193c328901f1dfa20d2afdd603116e57ec89656038f7a13bc2bf4de99bd2108420c812707c94a8689692ed116e49fc95090aca34b1ba48d256018ba62022affc6b9102157f6024913aabf74bb4950557f8b9e2064abf5477a97e51daafcc7af0aa21e6aafbce7d21f600d47a855f5812a4442af9d2ed227957c608e914eabdf00d40648f50abdb00d4aa455eb844203eca4a55e98256453aaf3c2bd0e564a728d2c7af0aa24cca70fce7f26de13fc70f927a9bef0f8c6fb83e4a4ff22dc1c8927ea3475714a808e5f2346467cae691a4a63b3f9c8dc931ca4b70484a1c8dbf03a5413609881f9209a496c0f755e5910e023445d55e3917a1cfc90952618a0238fc93055e18faa1ba43ce4f179e2e3c7aaefc5d70c3d57762278178abb722cc3ea938cabb337946e18e80abaf369c6c89432aa8f38fcaa355d58d4a3efaae9c115229d574645b844f2271573e0939536ab9b2fdca258bf8a383571458791c0a1672cdc85953eba7d622e2ae5c8471f1557262c189430b0d571e10682091d01387e2738e231c3e22dca59844f2159571658181bb16094d765948b3526b956de01d9128a56f382445c84ff256d56b645a8eb52b5a56daae1c3e912120f92ae0c103222156fe80490d2ab0322dc3de9580ab7b08fc87d55bb842e45c2adcd0fb116556de34288b2ab6b00ec16e9414ab6700ec80755b1a812336aad7c6e50dd639fa853c041227956b69db8eb49c7738ec45e4e4b8bf24392932c15f24c956a681695a8ab073c6c8494e3b9c764452a09c8b71d0200e4a094e3b9c76191c45a52a1808215faac2c27d266a231c22b91209cc336dc6e192429c7738ec3a98e612b0a4a84ac18e4b10b6396aac1cf5d0a9e139442d94931cb63bfc30d9583116950762a786eb2839416e8ce91989cc33ac442d94931c96396aac2ce55024e561439f88bb0ea638ec7308e630376386c7498e170892416c10b820f042a22d43258f7924ce193c2b18eb51ebe3aec45980a12b5a09f41d990a704fa158c933844900760b74028941509ce1b84877927b0c363d62853d0091b6a07d424b84930bae4cd472d8865214e44849f4924b1042092c24683e0a0b706ec45a8f792b5a11240938e93205a56a49b2815f091a40b482d936528b956b645c88650d5e1bacad5c4ff1e5556a68048e8101160752ac2ce611caa56147ae8e4b10b6396aad3c34111ea0d0a730ce571cc24f9aa18cb151f962c74a1855a5824e568a731ce591cc64f9aad1c213265155ee1cd957aab43048c0be559b91720ecc02d959aab3f1544ac1559d9cfe50948b552b7a9024adaacdc8b908ce09f488f5195823e4652accc8b908ce0a4c88f55979cbe22cc52a933f1e15565680481f49e273c4c72fca2b1d6628b272ace551cbe4f9aac9c5010fb61c72ac8d37318094b0e22192c2ab1f1a1c431911aab1b1b743718e7eab17049ca7755899cfa) (ReplayFast.packedGroup 6 0x5fc9b281791b8200d49f09035231e3744b1353e19b4207340e98e811d46576474982552aee51fc9f0833a9e43049c58a88b721922f8c6248da1039a074c8658f252aaa42b418f803b02d230cc7408aed2c0e10447e68ce51e4144ee7fe88309afb3c0c1f05435814243da895d12b116d557e374955eac17582ca1a88b49b5f06746c69172a0c7085c30188bd1ef23bf4889904724d64924290906510fe224c831858301463fc488854058912231aa1ac8bd291a154442d85f91c9652b44158831286a1bbc7fe8f792226528c979924f219a124409383e1280a06e46d785f91b5a42aca7988b31d7602847878e7d21f635f47704daf9b5e44ec85590351db6589e459825b2731501609388b7074e074c6d090cb2aaa3c941b190ad00765764a029008ac4b096c8ad5477916e09eca3b513b916e09ec89d803506d644f2b11d2db28a144ae89688e122555886063809d221d582e45c86e92abd39be6e690349e0710442098e80a57f1a9444392bea76f3aec34093b7122e02840f654cb987e3144a658f0318cd587ea6e8e7f09fa3bfaac2c5ef27813d460198f50a7eb02849fa56179d76426294bc4f1252d58763d586df0f45467e34290ab12c23ad2847d08f2346467c6e3d0c917c13bae1ca9164a3df3c748cf52ad8d324f5ab08c8b7072244f2979c8bd2542444aa46c8bd111652326e2cf3b22f1446e343911aabcf1ba441a52c7a4d241426fec0951d0138064479114a29f047c8a74dffa9265062845c09701fa0d448b752df8d5a4b7a9e0c6d527813ca68768e8309ea43aaa60ce072981582632496089efb1a043354e6d916a17bc8b04de7916e01046f34df995b637e2715ce2b0b0543a66eb8db4a5b72fe445c88b717c6432496d4e9f8f5e15fab04c5331b3556b615091729bf346cc6fc4e7789fe3bfa905c69f24154c76779931ca2d34b54740960798ba0d5462f5481907e1b5441a4df99f9a4c4cae2531f97f222e45f68c01263d469639a91a4a5ef385c97b51799fee1e8a9eecc5d18be4b549ee9000aba704acae9560f8d4a40329fdc69f0d6a45aaa61d4c327f53a5e24d9032ac0b18e43208e82a9eb046ca7a4df78d3e4be292dc2170cea496aae3cb3d2b8e2cfa9acd03726b213d44a59108ac37524c3e887a2a8e713cc77e94731cfd584e08d914e9c5b38c42c28e251c5a188a718ce271c62188a6c5cd8b11694b361d592cca543049c72f56158dd250f2af9d5c92be6160a70fc7bd26c1516ea2d858509de05e2afec02f2bf951fe2c890370b2651faab9c6df0bfa55ca846c81d103e2322b00d6011cfd49b627e926c9f4b1ca4741513b916e00d489d82bb21593c0e7d78c32a91f38cc94e4f9989fe52caa95ccd319ae54aa870d0e11f31379e89e90ad1bce523a6c5c5511b15397e248888707c5362e6c588bd0c8e3d326c5c8bd0e7e362a866c21722c13ba67fa8ee89fcf3f9c86655c5ab8a397c7815501aa02571472f8fa49d43540472f95c51d413c86a808fe71e414c6ea808fe7263546f6a808e5f2b8a46f48465375aa02571472f91bd26e9467ea80919ea3ab54048ea4fa7aa023e9a843ce5f210d423e72f95c5211d469ea8095c51cbe46f48d351b39cbe46ca785ce5f1e153c2672f8f089f9b57147e651c3ab8a470a8dfd5c5237e2c445934e9b9fce3a6a7cccfe71f315146a808c2c9bd357145875291ab8a2c326f5d501185d362e45e8421084e10a42128d8b1bd64a446f488b90bf2484c3278651203e514470f4d8b917a049c21084191b1658549509613042e19d433786790cae196445e812708421064328864f2b1a586c1f18489092237dc32581bb085205e4277817f10b620d488a8839093658147c98e972c1e118c45c90ef26a23de2b09c12708321084b0952a1a54258542148427083222f410b81270cea05fc0dd864b0c9e194432c9179092212242418df9091a195c9b2866f0cf2108442d91150936520445e812708321084b035481a90222e480f883522d222f40938419084e20dc3fc92f91cee56b442d8ea30f5e5822ad6c1d503f656b474f935b21d239b473390b91efa2014794516987ca45a48458dff1c0237f40f981f10bae0284963508b9b8222e445b8419084e216cad6847108e6422caf3912d297e37140d581f30bae3ca2950c12708321084b094d8ba8321bbc3788f7927663de490983e2a8a31ad4a28560faa3e583c4635613a766584aaf3cde31d02105474787ff10462084af38e82a2d30f948b48d8aa90322dc23195ad290244b4a5f960f9b8a06ac0f985d70c4d520699a82d71b8a068c8284df988ca06340c391152b5a126c0f95179916e108420c842710b60f8c1f581d3039a45e4aaa8df92b5a3a8c18f92ed08c65204b045615917a5854b0788bd024e108420c84270852216c88281bb0c9e1944950958d2c360f941f196050bf21234248958d0f7a049c88a92f3106a126cb08817902fe4d946e092ad1d46148c0ea81fb03ee4024aec90b90366378c6ec81b523de3bac9a88e1e9dd722e4a4b833b1eae02847fa8d791dd54ab6277958d0afe40349b080d101ae1bdc936935f255a3a52950d60f024e108420c8427085206ec9508ea30bf2371c248961d1b8e120c2468489092217e49508ea3037622f4b0b86510c9e407c213927f116e049c20c842910b620d488a87f909364be473b961103aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3014790cc1b1bd147565f091d4ad275a4c8048f211d015a4e6f2969184aa0ceab47c3ab014251ba87bd0fb21ed5a361c39144ad172bb40d58aeea3ab4244b1b945121622fe478e5633aa3e0bdcb19503ba076080c99a4f0d9aea02546da4f75a7a607bc0518f74ac131524b045639ac722bb2a39c54d1c0e51caa5ece0b1c2252f2a67c6db1c22533a936c6d70a8649b28e5d1cb1e193b2e7658f0ca39b472c8e64f119d96473274dce9b1e213c6674d8f189bd737ac8ea55d99bd6310a6f4cdeb18813ade75b8de8a3c7478c6f450b596c242d2948caf925214c2ea49930aa04f085c813566facde22f2b07d60f11755886b1088b2a15342a445a5643ac8622d28cfd19f1169585639f9614a67b2164ac252bfa57e22ea905c7372415530670494c0ab6b56d445b52b79c0e4adaa99c5f72a6554b6a9688b8a50b383c9424f4f9aea35c47a75245a48a22ea953ce0f1c224a9a7a8c0bd1ea155c63709570aa1f3ff4a8751fda3fa22d2978c3c525e14e0636b9380a9531d14a544ef19d9a3bc2a65d4cb267936a66d495d8ad1310342078f30ac2f585c887568791664e2c9a553e3916603d49f1518b8106462ab42c3a32a3d42368468ce49da301440818ed0ad07085c8b055ed850e57b2810c08520415a06b168ceaa863024ca18567f82ae055473e55ed82ae57b2b3ec08b22dd59ee33c866f1f2d58b6b168ce2abeb22cca2f95f4acf31ba441555ad853e56b288dc89b2235590645a964110b617e445e8895208e4f1c41556779d764262afdd5fb21593c5e5a38f16abd757ac4594e2f9c5e45f2b3ac7f90fee4be2b19d6332011449e8049628a6b319f49ad4e179166385c9ac5155a2aa25d489356738fa25872b38d58d255a39fa7e6cfcd235159be44291149fc71b7c3e88fe2ac371ebc2a3961a9d8b3b1477a566d82fe236c0be54d1a9a24a42a28cc1928a159ae3409436acd31584a494f7d8bf23df2b33c39105694bbe24c8261074e4bbc1479588accb1244806566394da040c53550939d223aa2b1ad63511653c6e78d9092a0e7338c6728fad0826104483953f5a7ea22cab30c5d7101d597e01d95d0acbb205c3578810a7cb0eac9f2565b8446443ab2cc6e9105542a634190a8acaf3c1466d5655808215fab29c72905ea424cb028f1b9bce3c6ab28cbe3116e22e45fc90c923dd3e9695a9318aa5f3034607952f1f494e9635a8ece9c5738ac2bf53d990464f62a25d45128964e92b20c85b2c82594487150cb916602841d5849911720984787958921f6015c14a90cb1f5159462fc88b4ac9f3004b1b564d9d664262b25c7ab0dbe1e6ab24cc5d18be484e1a98359118d577601e95dcac8b3a44740560b96be42d2b20c85b116a59042fc882aac83590445a960b2c8a22f445a92130ca2193ca495645917a5914328864f2925591e01a9034ac8b049c45e911327664a841f683e0ac8719143399162a6ef0d6c9bb5641889e22da826d51b209950ce6c99432ac7f2bdc948563da56a41faac4cedb2b1158ee16b938ea5df098476d92ef2b1158e685c8aeeac6f305ca28560baabe22d4725960aac6b088c770560b916a22e4b05885b116e00f445e948d0426113cb1a85ff10561bcc37786f1215a525c7bc82d72bc6444c8048491024e0f840e581771b82021c79256358426049c0bc563385e2547ab18c91703d958be0db813321ad58b67818ce4ac57192ca1b540fa1f6503ab14c1cf12060742b13cfcd163d3dfe04c927c9ddb046c0c04dada4fa375c80453e19d9a20226f3cfcd2129512618092499e92413a790cdb703dd4cde6068c0f266e1cbc464506398ba317c96a93769fcf2fb460053778f064dda808c5230f064042aefd5df03dd4c6e60b945118794b6e0ed81dd06714c7e98f9450ac1f221cb0751ed806a45ca865cf572bae0cea6fdc8b904aa0b5c7ab560595da2bbc9cd8e8f2c0953c645a868129e14bce01a81789e3f3144a33504f86860cfc12a904ea863020489f51c1813e461c6eb80811d01525e45b803b05ba42b2b05d60b292e1b7cafc88b4a92f525c45e8d152c1631cc3d78ac91e2a478c8e08de914823c4ca689291164647246698c4919e622dc5f188b50aa23e1c88095f9291a43f42278f9511722fe437986f10dde2ca49ae88e721923de4a1891cb2226528c9278b61239a12444428cc1216a474c093937307c2301460d8deb23aa3c7c45e960b292e22d4afc86f10dde3de4a5188b7089e444c248812707c2330487e924f25e6440445c87af1f0e3e54a4685511a2a31cc6698dfb219606dc25484af23da0f446e8825b27320ce445980a320ca550c6ff4f1f88de432c48b8b5116b63c7c5f592db1802514498d8c4319ca31544118411082620748ee920327ba477ca418fe728ca319c6288c3d186656d4740808b0396418c86650cb824e22e447386f317f2154445b87af21962ca45208f1329a24a4458a8b1d16622b2478a91e31bd22c8c9ae91c1239233cc2ff8193219a435cacb8f20a197491cb0c90cb042e08548669249289249a48288fef081a379a865c1d3219622e40fd90091e4a09547ab5497ac16525c72588b4a92f22f4aaf88b9292e52b43d788b7116a15447c395f9291a17e422786ef1ef2444ca5192f3249e4334248812707c24f842fc8dad231e53cc45993b71b6e3bb47bf816707a605946b283d0a7c3) (ReplayFast.packedGroup 6 0x54ee45e88952a755c3e74290f2ae470cfc7ca9166a623084c98855a19e9248a4ad05211889e22dc36a8ffd08864a92b65ceb322e15b1eb63827d116e0a4c3798551265622f2b63c8bd0aa25b1c2f796c3220619446ff553f9ef2493ab63d6c71166016ca9f96cb2c4a58d48ca90faad970f24b6556c78bde0e9c45e96c70ca2193c0dd921121fa5c8cb8788b72a7e59c433a893508ce5bd493491910936224c44791812dae51e48be85b10b6649328c8d6c7117a464488a887f110a194432786752ce245c491a868b29261ebcb7087c911924aa4b8851918e7e22f2b63c5ef0cea5b1ab87d70f2e4619d4b3884eb22fa22f43de91910e7e4beab87c5ef0cea5b1a908d7232ce219d445e953f08ce43f41d392110376193c328970f116e11042f792352dea3ad4934868b1efe126c447918128f245f42d9924d2dad3dfea9f970f116e110445e873f117a4a8488a524da552407c42c8834adaf49a47a696d6a8f322dc2769479215a0e3c792924d1efd5c3e45e92112e4659c433a84eb0f7a45f48c892112ce25c8c33a84eb22fa5c3c97d4fc99fd255428c8c8710ca2193c33a85ef108e4644ac6883510a23f2297dc8bd0ca2193c2f788472cde563488a883510fe214442b92faae1f22f4328864f0cea1d149a6925f1d6a163c3719272a42319d42f796c6ae475c8c1e483cb24225c8c45e970f074e40148798e8500b25c944398f7927025c84acc5725ace21a149385211a42222dab87d723079622f4823900521e63a14b875723aa7e4654b9188b72c4a4842b91d1952ce222f4a9f85ef2c4a0e9c8028e7d1d0a016499e95991d9a52a47bc90aaae433b34a67571fad9e3692b8ec68524f13bae21f84a504323baab8dc1252e320f829e8c12727a159c6759855f1166016cb1a570f9ef23a2c327934d270252a476683a7200a5c3cacc56ffadfe22f2973c2ef25cd3cbe7979670ae3337046db8196ae2f3f3c6ea911eae2b095c1fe56c38cea5b0ab89cecd0e1a447ab88c85110695c3e02c8e7cae1b3de48895625861a58927a6c2d71e995c2e7d391d6ae131f34ad787a2aa532154a9457079fd21e6a6fac2d705ba37d2926c2db2c655c1680482e72a3d500e0ac9221032d40eea6f8e7cadd719dcb754df59bea40ea7a6c25522414efe10b93be9b97175c4044ddb9d9a1ae4a6d553f917a54fc379829304fa22dc39f93ceaa7f22f4233953f1fb222cc02d83b31bb6372c39f8f4d28060f6c1ee90fd0142088cb1a91111d664404b6a9705037649a4a218e80a80722f439f88b30766016c45b87ab21fa5b8c05082232c6a444475986752836500cafa924f24995c1633a8e6ca49b04b40fc81ec9b973f64a9f8dcb2d9722cc02d83cb21f658d27a6c8bd0c8e3d32b5fc3a700b6028411190fb01e148fea49923eaa7f22f4a9f86750aa23facb5f86511bfd5afe33a92e2ab7b22f4323888b222536968048da51d0154fe1d38fd92dc622cc02d96350446588405091110cea3acc45e91032a7e4654ade55f5916657d4b5f553f91660324233805b1bb6088c90288b72a7e1ef427585210b025b2cafa81031b923a0492690faae073a147bc570183c2079c0e956ff912a411a8cac1b723295bf673e90352329484680292111cf95bde33a96f6ad9722dca6d96cb212e4abaa66c67529995bee804810b2a3d5be67ff81cf1d4654fab7bd36f22c15bd675d96e8ade307e4b7856f380a63f3ab78c1fb28255bae3dd96eaaddb157c3e896ecaddf3e541d78f86addb3fa4a585381a7024d447bc53bfa9d64efaa0fc8bd0e72507ab75c885224551eea3d88bca72303649c856e98cea15148b856e7907620d2b72cecd22d55b460b196d0a55f4abc45b4df58416081c7404df39be637d489b56e39166016c11196d8a49b045c926542180b25082b70d4930f4536960438da4adbf1ba4a3456dda35643d4b1f4ddb9ba6376c16a551d916603cca8e56cf83f25b3ab6dcdd31bb65462b6cc8b307664fd2b6bd0512dab014cb69c2dd28415b460b08e7cad9f04947ff521180b24842b66c3a707015b2e02d83af29b61c9c16a56c9916603cca4a53a7916602fc459822301420eac9d356c7a2c2254488b56c58ce65b0e2a89160a16b2d1c85a5695a6e65a527b3cff51ecd5b067cc9172ad7f040c74056438a8a590ab5ecc1b1bd559066c59640ad7742c45f14ef18dfe20ca72dce5b1de1521ea4391249e7f3cfc45c56b984264f6ab5bc795213158961479624ad6b22e45fb90b123dd5ace7548e8f20295ac645c8bf92192593aa18d4311cf95106109930ea5574aaca204f238886049c24683ea9dd712247754e9b9d363c8ab51c69923fd4a2e766928a9e7f3cfcb51529b91721f6c94d4ecf91721ae43ed8eceaccf1124b3356af8a0238fa79cc6850be6499ca6e8f38accf00f4b3356ad89fe53f2b55cecd0d72541a70bce151c2d3f1e2af8fc69deb319c77a56a9a9963bd2aa3c8b911661a143ea9546ad4f499c94b56a5a95e3012849d09320295a8e27c8f2aa263499c89853c5a78a39fa72cce591d0551c687d9470ad4329b47f88a6aa9eb0574a7a4f07acf6203293fc8b7050a49faaffc8952bfd3c6678c8f06ad3f22d4323867325c55a7611180a1075643a2b29cbe3116e58dca288c0d181e594c78e4e319c623a0ab4dc6350c6e2322b4ccff50c495a5e78491b0ad2b)) (q (ReplayFast.packedGroup 6 0x533e76694ceaf2b1234bca4f7d8c963df2bdec0351b715eee73f84fb24f5429e45b827d214d3ef67de88b8a26338248984eb79d6e2bb48f18f151592244c57757219ffa21328abceb30195496e339925aa38306e48e057678daa5d9aafac5b52be9586e39a961aa55f4abc8ab5735ae6a22ca9c7d38f116d5b46b689720acd759ac45a5453a8a622d2b7bd6f711693cfe70a8f3e9e733ce445956738e6a59caa39ce0b28e541ee0dc907aaf23381cbc85789af1222eab6bc8952dad5476a8e88b2a91319cca44524d8cea49327a6cf4d11715c762a2971cad875b0c45a56e9add222d2b62d6c511695ab62fb96acadab5b5445c5667850a599a88dc86322354ab639b92acabab575445d578baf1622d2bdcc87b11795da62f99768ae730224b9c53178eaa4c5ab75c84b2dd546561e59194ae273e54b895231852a48c2769c74526a1462e0dc918aa9bf0a64a6f56098e765822a67ce0b299d5b76b6e94d09dd322dc1c4922c9def022c9fe5733a92222f2987cd711ada4e6abcccd771ae64e6a7b5d0352b29485601e92149aff22ec122834929693e363eb88571f19516e2c1821728b550d6a1a88b2a9032164a40553f9eba54fab0fc8bb069252d46e98340a9b3125c24994d89e873d24ad3507b813e41ea974c3e725d205fabdbd5cf27fe5172ab9c8b50aa222d4ab997b7052622e41bb842f117a0a1445b960d083e0d940938f42aae75edc14988b9116a0a1445b829d117a17e442f841f086a0dc41be86f3278620d4ab988b50bf222e442f918f22a2194432786fb2c3d55ce459957301425edc14288b70de622d42fc82931172217c41a88432786545c1bb842f117a583420f843506e20df46bf88b51ed61944327927b007e51027b5c8b521325a0c343867d1ed6223c7a290472f3155ce05095731ef243340939617261e539cb99907d031e011c77b8ee89e871d4c7058e0f1c224d4435a974f11764a9c7ea88ed07c53dae45c8f6b1fee3d0abdbc6f32f6e22dc13d88b524ae22e26bfcff509fe3de4b0b57b7af6e22d26e7cdcf1afe3b4abdbc5f921c95ed68908d87223d5ece45980a129a95ec69258e830d624f9a780c1271e015ebe48b81ccaf5b22dc01d97ac9e03113c78051d5a3aa22da8c0d18111795eb616e9254af57175c9aa57a99e4a5e92b86d70d11795e9ebaf9008af4b22e47ab88e722415e8e33d9122a783217c9e057a19b1a0602bcfc8b50d0a3de4a79579d916a191cab6579b891a0904ba151318ba244c43f9880eae6b0ebcb9a531d99ce345498e5341810a06e40e6577ba06e5deaba6c331066607b2951c38b07064a8aa7ccf0329f23a028bac1f922e953ae093848d29d6573abc9c1fb2f253c8e1e18e81203609247915041916613ec2ad9040a4b719d492d974ca5d34d949744de1808244a29c7c8bb048a4e3c6f094b4a43f22ec125921ea9b722e414994daaf3322ec093808d091a3da49b29799268158aeb1588b4a9b7119ca6d57999b52072abcbc3c325463da28b2c4a522c95e5604581ceaf27022c0e553ab917612141af93aaaf231b8c77e94fcaf1f1124a0a578d91921f2c8b35643ac8622d2bc5ceb512c24262bc4c08b069a4522bc3c1bb0c8e40a2b9fc8b908da016cb9f95149d9352dc76e8ec911654d0e45e874b26855e164439728af0722cc1d99110af033c946fa977f811658a2960c5ef25815df642c86e929ad5dee8be85870b023a8c976916caef33e541d5879caeef17ec45a565f916e0b74b2f57758d364f5a98bc64d262d564e4329592aee73b3435c833caee337549c7576f916603e41d290f0aedb216c9e1576b90ca2022bb4c64f1e695d9e42394c8aecb3a8c0468f64a6f356bc9bc5763814249f2a8ec2232a395d866c48d8122215d7e0298f9aaebb07ec9e9575b8f9223229ffc2170cea02149329364abf74294afd563383f207ecb1982f305f63a02ad9c8b7089235b46b795b2a10b481c45d8f4927fa451c84293feaeb322d42fc918eaeaf0b84a8f57559b265c92ba9c21725c54e269c497518c02180c7ae574f9cfe3d748c9574da48e3a02ba5c73f22014ee63a593b8a07743fc81d5403825a500a958c4432561595645b916d227a3a8cb2a5749916a499c8c74ebf8cfa1a1c75f5747841e074a898c5d122615d1610990091b4a04847ff5743824e4072ba0c6d329615cfe493912e9b2f368c6cb833e9b33369c6cc833ea7fb22ec9fe914aa18f2c749ae8b37218d4e4e36f9392ae7b175c2ea81eaae77085c0dd9160ae730d3404b80f322dd3b5e7fa85011dad59b6221812724420564b36573784960cba83ccedb20f15cd64598e7d21f6015c9d457339ffa211c0bf5731917209841d39515013a4aeab0fd01f2c3d5cbe0ce8d8122e55cb612f9078acd7499cb35572b8e4e3caaa29cefd28a55ca645e873f22255c9e0ce803724ed42368468ce2acb722cc04d965aab33020c9e857219cfa4834aa453818786406c96156fda1e65bf2b5acbe12d695c9645c912f12563d5a928c6b524a13dfe45e8f5d222544fe042913ea5f719cc246808b2913085ca444dc39b8636dc0f65711825a435a9d0c8bd0c964e82926c217024e05e2987c55122c2085c9875479916e0e249cb56d7893602846eb51818c9644628c8c1bb0c8e58a28bdd545060245eab7ac8bd0e9640fab38c30124393f8e3d9874b1fc5) (ReplayFast.packedGroup 6 0x295490a903ab0bb5a7c7ec88b50ace15ec806857d0aee085c3d18f950faa1f5c2cd87c90fa222e4a6f90051baa617474590352076499408d93db116e4c2c1c68301011a40b47ea96e529cd4c2e45b8e0b1c2215ec2be8577042e22ec9b08f550d3221fc9578e7331093756328920ea01b1d543a9879330bb22d4c2e9748a613627498487550ea61e4c7585309b13a4c243c8983311694c26b6e8f13148215ec98485670afa1e8c377979eaa4b03cca9253098bfa1bc49845805b00a4032a6dc8b929b60a4c1d7805b1baa3e6ac46c8b7007a11241c8828521795516aa2873f311a569ac4ec8bd2dba3c4c520857b0ace15f4c4e87550ea64c2c704979eb13b1e6c37786f12f3d626e45a8f792e91626645c825b313148569329214b1330a4488f587bb0f622d287acadb21ea61e2c4bd0c72c153a7e2a88e9eb12b126c88c5081a8ca588c84058938de655cca0c53698faa4da2c48c7b31fc136ee0908dbb03a5413e7a492490936413ac47cd6d1aea517277bcf491dee3a026fccdf9212962361a488ba9b97224c7284f39b02e22dc2fc913b1e7256d2827d04f2b4e23d476682551b965652c45c25b1ba2569ac44c49b2f71621e77e882ab10b19bc33c88c8b107175c24d8808b1033fd47e751d18bf2216c41a54e18bf25382a96c8b90d722194a9651cfa39e4744ae68c04a71b4e3445956098daa1ae49569608ab271ae4ac951b19e2646c2c3fc7db0b5561f656d9878a277216c2fc913ab0f717e48c7543b8e6a50eab22d4592cc6591483f53a5a74a22e2c3ccae32c7d61dea499832a7774eec45a5875891a5b3ac39c889223961c624d950ab0c722e46ba8d7730c5577e93e95dea8033a8ca00586f852609ec72588b6abcf2164af3586d8da63f1a9a7cebb0d0207b28aed15d269e6012b43c2212d0d55e6abc9008b0d715b498558698d561a5cace5867966a2d228b7c0fd06ba45bab27c8b917ee42c4b2757a195da2bbc31e8643119150ce42d880ea9cf569c1a68f4929ce5c94a1997a09e870c047a15865874e3d32c31c3a72f513dfe3788f7eb0c33bf4c1e585f8ca2193cc1e52f79c264bdac2ec64f2f75616e1cd88bb240e1cfc3cf52f79c2a4bdac2ccfaf1175615e375970cb0ab1244af2916cb0a717b47ae58519c1e54fac27d5b524913e464208f8aa9ef1244a7b8f91222961361cc951eb097126c9f34f398de609f441552ab9032173c406511d89364472767c8b30fa21a1445c8ecf2556140437586e50a623ce47a58e7eb0931b849844dbb9b7636fc0bf57e3afc622f2c23cffd089220c2b00c8b7205a1124ad9963b1d01545645c825d2a2948fe42d923ea6631f347ce525982664962bfcce7f1fd25fe2b79c8b91e4a11b4b799330ac132274b049600b08b1ba492b5843917a193ca9d5841917a1944b7a583f8f3a25fc3cd580b8f66602a70bc6851c2d60f680f97eaaa470494a91567990b259e2c1dcdb3030551261d39448af5322e413d97a8b073126ca7b58378bde5332aeec1272bb949de2279276a7131ba49c4583591763d249fe58338bf260c642d882aa7134e24bf55277a45e48a47a4803b24ed551e45c85012a8d3d563de8f54a54f1ad4953582f8922444aae0c8b3009e5702c16cf5d279d4f3636f93ccb057139477f85811fea57d486158299ffa11044185701a29e047cb80526d8c0649b2949c751252557ce45b839b007a486abe4d7c92be5609e125909eb04b22ec1809274aaef55dca2d88b6a9575634a55554b8476552ac11cda125d157a608c95e8b0431bc477f536b823e4daa718d5311c61607e05180a1303b22cc342855f2555606ead787cd22cd606673f90972d59605e45b844904fa56d27eec8b50bde3f72719ce3f1d7238cc7415815916e092cb2f5813889206648b958118e7e528ac07c8b5037617e48c7580d847e5d0a9b3c49926cd5ef645b80352f7a50340bd52f3889243cc09392f2b0173fa43ce557baaf622eac04c6851d763b82975c15f05164baac03c8b30abe1f5471f5805a40a49fac01c491091a22ec39f9112a4bb381c7f4925cb003179c9c5c85b10615a26b44938aafff2164b2e57fd84b20d2419e57fb82b25ae2aa8c7d50da65542bfcd4252ee95fde14e95fcafeb36849c05061853a418289acdd5226957c673e90f32be15fce0cc812303054076120901cafe30284aca57ef94da57d45355487916e1eaca435331a6623a027d1c6e91f455fb62798efe9bc32164aff52bda12e4af2a05c38928155f7e3a587cd0dd6153c3d1854f2fbe22dc37585fd2fd6460c90386b90f9a216441a8ffd09fe3782bf5c85910555fa645d83012f1158c6b1881ea9bc322dc8b3871d1dfe0b7c6f057e79c16381c844c85921115f960dd9118afc72254b9989632231443e16382c5221d5f861809302afbf1d2c3e687b30dd6153c3d157dd8376191c962525d8bda4972b3ec0992cf9482e373920aafb75414846545fa8be45babecc5510fa64e52adccd651ac63fd428095b925d55f5e24c95889e9714044328f4aafab37746f283e0ae831f54ba057d38446016c0cb4ffb88863feabe8d5431eb95f3e1d3904eaf87129cbe157cd916e0a14a6957cb9d9a1ae4ad35479916e0a14a3c57c98b0e5724be3c041116d48b645b828b24595f167ae88bcaf870ea486f52c584264b12be0d1a320b55efe45e8f71207d))) (q (q (ReplayFast.packedGroup 6 0xb549429640aa93392c45b56bf860222ec11197af037643f493480a1061e0c3402d83b32d7e03c46b1813306ea0d84b7e924303f6392c45b97ad1e4a3dac123912aaa0722dca8183011176088cbd781bb117a43f4188948d24d20c3c186805b07664aec76d90fb1d0a55249188ee11ef24d44a5486990a8a16d4be387bd1d9a45548be85851eae4b9c10b8ea3264d62d6a8183011176088cbd781bb117a43f4934864f0ca20c3402d83b30bde5b1cc5a983d25820c0445d822321fa49a4b178133066a216c92195cb03f65ea445b52c19db643ecb5f954925823b841d980411ea237ecafa8545230a45f2960d2c1116d540e187830d2cfd62d6379827b31695ebe18088bb2f5e22d487e950b093658bc0ab8edaaf5f5ebc18088bb061a43ec45a90fd2a16126cb1757af860222ec188830f00b60ecc45a90fd291a542c889849b09220284770962f01e24aec76d95490a8a16d43d780d72f8e16148be8ea3042e522409397aeaf8f13bcbe3529183763aec84c4f139e2658fc94895032361638e01c9254b1c33f347e59566b1bf0e9c6b882551e8563763e487a70f45636e96b8de6a75b22cc11193acb0cb22e413d9864b1b31234a7758d78ffa20043134fc18cea3f02b82cfe9317d6356c6a88b4aeaf5d5c1759008aeaf5d5cb8250df876e437ac6ad25f28c545060ff9140a1ab22dc27587b321a93eee43286b90e3943e67ca83ab21f1547e463951f1f753e1645d83011f0a49d46cf8e80b1a7192c84c58d196523f2c59890b4a9a317e484c4e1f9c3e22ea898c73f1179551e459855f2a8d3c26784963f2522540cb4b5897a38e2b8c94890f515925a5a8e1d1c3312d3b2e8df91a923924d74765582b9d7660aa708ce112261421e8e390869bd330746f455d9983a57626f5cc1d1bd5473e60d95d8a95f52bc8e757bba95e301a9b9d373239d3ade75b8b22a3c7478c59051a9a3c62c8a8dfd1e3237d5716ae291a8a12b571484a51abab8a2c7a789cf13235546ee78991ba9e133c248d55431a1f650c2c34d8691cfd3bde77b88baa99b17a4a6655b9850e56e295ece1125795376a6e97bab183630445a562b8bf258aaa35c44328d555163a59544a923524445e588f9ae6623abc2d78511793d567aa88b6b0ab221cc2a536b836e4daab1dd63b116d616e1c8985aac8715449c9525d9c124972c08d81111795d8e24d97629e7f384c79f54739c1251ca8c6c155231940860639020b14b382cc524d67861e359abd1c8450f6e5e8a92cc1b724b15fde06497f6af23382cbc856ad8dae5ab2aa3d54711655a8e45d93151d5a5a8c73f57758db61d24bba53338da64ccac4bd1c9312d47f636a92569d97582c7655897b12e3b2a8e3cf092375632e1869262b19f2d4478898cf237e632c8e391c916422c548fe88b50d06590a8feca571e1247f4a6858cf916a478c78a91bb15923c242f18a570d0a151433a8eb4b0cf2ca47e59866a14b091c85251c7965246fc7e591c6b19b478cc65d1bf16464722c64c64f1bfd631e24897b8b18b524c41a58c38ff633029b3d4f526cd5596bb0956502ed366645980971b3244427a5c5f31e9563062f990aa9e971a147a5518d826a4632b5ad6b5116d62fe3d98551307d40861859020acb722cc1d7965aa77b17449de58bda0363c0c6f0562b8d0258aac5dcea3224d62e612497d5229562de2219265086d3ed62e88fb4a7b307ec9ec52c1ab1a4b02c5ad2c1116d4e4679880d52721596e459805b2cb545568aa88b6adbb04847408f312db9436e41d90daa16f5164b3190b720fd62cec5792e8abe34994af856359166016cb1a58b184aa377419d58af9bbe0f8ac56c8b31d023cc40248fa8b15722ec1808d7eb1534814352927eb14f157cba058a59c223dc49eb58a39d6645c2c50c125201250bac4fc4eb1c85512eb58944b2c6d59f60fd834d2cf94946369875324a1539e12d90faa8633b6ca184d879b0e36447d4546f9166025c6cc946e9e3b531445e5451ac6e5144ae68f1ca8fb0e7c10e947ca43f22ec1cd921eadcb0324459540f83763aec32990509fa722ec0428fd2a2cb122c10a838b22c9359e6b48d67281d5fb627097eca8c722d42a894629fab084c81454cd8c9e1a14a66530b916a17d432790aaaccb29b453594590b76528290aceb3213161f6428883910694e8e75180830b05554645983ab21e14c5e62e877b18bd371e5fc88b9239e474c6e39372a04f110c09381cd1d4655da8d0c1b12341394e37492a4a1bf089c86f589db13a2b2433a88b4b0bb0b8cbab4ed591720e9c76a500d810640a2c4ed89d11794c2607a96dd806e036ac02cdc92a0d61fe280987eac1f22ecb0788873009456645d905d22b24814950551591720ebca8a55338dc254cac4ed89d2dba3c4c520857b0ace15f42bb8f0914aa4c248068fd92d3e61747299027262e22d4aa886e11172626c7bc93a31baa028c9278f0ea62f22dc11f927ea04f5b747898a410aee15f4c4e93091e1229542b3857b201a3f64b4f985d1ca622d478a90272aa21b8445c989b1ef2537c74393171baa40d473e852b0236493cad1962f2c7261f2813c0bf042e22dcc46980f0722409c04192652bb9409e10b902720523cc2729cf1314823c2452a8e8b0dca1b6c72988b9116e6234c0783912b66402490a918b01060c2cb329628a42b11247898a411e12) (ReplayFast.packedGroup 6 0x3c1678291e6b2433c1466e5409a812479a95ecc5718d9476e62a91daa393315463651bfa37e47228dbcd15236d46e668a91b8a1c334548704e658f3239943cd50c19f2a3aec860510b9d46442ac15cf953055378e0b88de29c2338347085773a7e25dcac50cd6f314153de24d94f6b233646445a591b892e646a87bcd6521ed609ec1388baa71b4e344594f5b88863d6a9e0c5e727816176c2e9756ab3f567c45a58df9aee637ab7bd6f71169383e70792bcb0c7618c45c50df892e437a89fc1b9227d58aeb1588b4ab8b46acae25165888e45929b5c3c726d549762b1925ca8e71bb4a395323a64651928d5cf13235558fe120967ea10f421cb1f591f90b617e441858fb889e63eab27c8b717c2593ac0dd81b11713cae2af868324e154169de9818afb75f6c2dc9504a26b376489a51539172454c4bb8f2aa5d70154975543d8e7e50f2c8ec12730060f8a7f0c79b1fc21d4c9335303860255cc981591b844a5f0ac8cd26721555a565f088b711722fdc8589694ad8b22f432385f92d89593e5f5964ea513088c9445917a04243cac8ad79b1b1d5a6e13097d6a40731249014fd1916e09ecb1694ff1fa25eb2901d2032b9a3152aeccc4923b6475c62a8faf186663faae6d1cf2b9a5762825d04b262e5a6ac89ca6d0b8229aa87bc8b301420eac87b53df8bde2114416569bad364f7ab08c2812c2151965fb88b92d4a5192b91c099069a4fc2b08c03d089e08fcb08586384aa618abb9c8b92ee65c8aa25cbed1802512a983c30107564c1ac88cb3f03fe2cf2c87cd771aea3aa280ace131c2a4052c85ce1b1c3a4052ae8cd6d1ade3aa2a32cf212d7663faa65d4cb28c9416e45d8c351f5e416aaf9c8b7007a0e6c12595f3124e5742c84cf5d0f353956a378e809d5b3ab472a4fcd9f9a63f2c86c8b307563b8aa28d4511879361632388bc9dc722cc11192ceac4f2ca4b134e4f8d7221644088e4f1dc5638e45b827b05ba638a6c9cf950faa4b3aa01d4031d01596e45990fb2cb639f26c7d0212df9641e30097beada35b444594eaf85263aba9dad6372bb1640e2a89902a1871b7cc5f56e78bde5b9a9cac6e91ec138963c48582a6475a9499158ff97d64b02b13d62731fd389e7138e24a087056c0ac97eaa5835eec9604f85a7623e12c77cf95075650a2a12d42531dd50fe42c943ea56322dc125922d2561457e7ca8ff50e1e457a712ce250b0d566e7db880b1d9a566a778c6f51de1360630a8f8aae7f22e413083b32e7d62e6c5c88ba9b133acc73650518936402c828565fa92e63ccb2f4f0d9ada3c32c82c7b31eba61b2bced79d007622dcc8288b50daa495ac82d9052f3a3acc01d88b71b1236044599043272a1ecc36980a1218622f47f293b4a0875e7401d88b3320a22d40638eb3116e110c9b292651d165ab445e8f791f123aec0509760af1f5e3c45b59038e9663ba9dac8b52d5a62447bc93b4af3b22d4c8288bd2f3a22f4c8186e920864d942ff885f320e363c6c98d85320a6434c8493650bfe35b46b899032442217c3748d8f035e3614c8288b3321613fc3118ebb01424442c84c8bb321212341f193410482499492b590d9d6617fc45990991d760284888579d9d665e72c85ceb31ef2495c745815d21f65062c84c85f1056583421a9414a08705ac7fe956b10be20bc2fc88b4b20f641c9b2841b1ffa410ac83c5ff086220aac81c181320605dac82cde9320206040bb99038886217c2ff8f5ab20336146c78fa89eb7113c7fe8f5b116d37a66c08d891f513eb673e926526215cde2469736a71b1a149c6583b824260ea78dcb291f963c6aa82d5051f5a16fc84653239e424c8c6f458ff966263f67e59566b1f7092c15a58f9af721fc49f358f7a8964752862c87d2f7147765f68bf9263e300461e95d918ae47748f08c6b18da43146248c50b1eb3aec34081f0b15b22cc05e98aca3430dec639568b95da2bbcb4591a1273563ce379920706ca1e6a899c19d00a644caa15c15928555456792951526694b3696688b2b1e346c46f3958317ee22e48f79665234563be3d99332b1db2fb484853398bae4ce2c75d67b22e163a61c49670aac30c14ab0544d8372461aacad0951bce5164b1c55ab91722194ad54dfd9bfa56527e0cfc1116955ae2219364aa5f05642249246a9973124a655015a02a54bc45b90c911713aa6754956b2899639eb5e95cd1bd563962a286851f11461645b8e811e4a638a7a8cf1321ea2b22c71c39131c555a61308499076655a2ac3c1f92b0d5dfe0fd977eb12f2b6cc4b52c19e4237a4ae6d5cd18013b1e7638929225d4c9e45983af27c5455624d98c6a96f157ca5b5351916602846c152b19cfa43cc9584ee19166015c77050a5916e0b5c852513f813e0c1489f55158132124c10081f0a2bf0954b924e559fd24b7c73f4e639cc639548af4f298d0a178c79452bb8376511ab7bce0d1c1e1944b7b4d69917235ac6b492bb2a2955e60fd901b2af1552675d9170a80b120ca0257af8886049c1f084912e65540e221924cb16b085c109857e9bc748840b782491bc60f8299dd2211d0236248b9528981424a2448b933aad7f22d4b5f830f061a62d4b7e8d632bda049ca8158b5b16a0c0445d82232f5e06ec45e90fd062249a43278651061e0c3402d83b32a9209ecaf68e7d2c5e04cc19a924303f65ea479298610d6a)) (q (ReplayFast.packedGroup 6 0x6940d18ea4a117422c46355478cea178c7ec959f25c63aec0dd902520a63d8687d97b2b0ff22d4c9e88b92c1a22da949d6ad320a193caa15163af965daab29cbf717c63d4458e8b312ace2fac60088b915b658dcb2996652365386e5fb8be317d630047e58b2911722c54b2955959f962ca458a8a411e36560c95ad2b5212a565470d907eb2331514342991922c614c4949856930fd63c666499209f4b2b6c7d2979931e13e965fb88b915b647bc7d298f09e7f217c37488411ee5649678299249f9b63f47e693132b89498645c9261116564f645e993d037622ec2468cc1186a2fdc45c8b1514823d4458e91bb23c6431c8df8adb116a1944325864f165263447e58b31239664ac7d38f3f049656bc0939237089e0f8466998452f363d8445d88b9308a5e6c24688650ca2193cad785510496178ca0e95471ef23d747bd8ee7288a4bb4be64f61959246c45a8956728ca3d8445d824b07125d4cb954f6198e63d846248faf23ae417c8f094832b6247a4c168be317d63004b298c3d18a2519c66392e119ae46e498e8e9b19ca4384411882108261044779931920fe5edcb0291bd0bf23d7c52b582dad5a60b2be6d37b010a4ac27bdce8b0882178c33a85511176092c2468389050a40847bd94792f9a0c041d58dbd2caa0f2c879878721f635e49d29549259d3dee45d848d2eca4d8ab95c8b9091a21947808389050a5e6c93290f3256200d4adc9097303263ec35a972a9e7f30d452091bb162a478c7a890c7237e2c74c9e88b50c9663448e5992b1f4e2ca45988fcb0c9e194445d848d198222e456d88b72d2a5ab484b981924ae3a2c2a89903320a1ecc7ae8c491166295cc848faf23b6408482f86b523c2049c221916f24ca2d44669956710ca4a9cb278f3f1ef60f8c61e90f318a25fdc77a90732b6233ac98e8cd7198e46bc8ce95852d6a2b24ac191b11bce58f484a57b78886049c24682172f6d45be9b6916eb27b22f4c9e8eb3117622e4ca291fd116a441410b86751e026114093848d085659e28fec8b9116e22d48fe993d116a3acc8828127042e22dc45c96ad11761234221979b249a64f445a88bb2f365c0445a88b71ee26514c7288b4a49b1b4c3d999091d124d049265945917222d4ca29613308a22ec2468f01024e5e6c9718217268249949795613916a22e445b91fd116a22e445b96ad024e64f475988bb091a110cbcd9613117664f445a929b2f365c02b09d2e30da61ecc10b990926823a24926d2651cfa35ec9265941b25a4382b80c3010886049c759848d0bf258aca7991052156433475d88b329d64d0487d88fb01424ffc93283cb036e5c04874529b91765e6c45a88b9116e64f4998929b117222dc45a9331328222ea94dc865253622cc87d83cb036e0574b0985d71dc96516c9e88b51d6619d48825679a6824bcac9ec8b9327a22d42fc9678aea722ec1858fd2b27b64f445d8f012f3622d4ba9867525c55d4e89f92652ea64bcac9ec8bd327a22e445b88bb0886049cbcd99451b2622d4b569677117222dc45a8f71327e22cc34294f2acef3e747d086d30f6615447ca8fe1321244fc8668e8924ca53ac73e976502f235e4b3b92ce9b2764f445d979b024e110c45b88b9116a5ab46c988b7117222ecc9e88b5328a650cca3979b227e499418088b5024e110c24680a107564b8cab982170cea0e04a75979326ca0c6c18a83e12f960cfc781984ab28f22cc34294f29b273e7436987b30aa23f84c8490cd227e3a24a7592651cfa5d94a1b81791d7635e46c9593f916a4cf4c9f868529e564fe1d580a111765e6c89f92650602129c8b28127088612341b492e324ea5e2410b924d26ca05fc9748e812b5243cc0d181a51af23a9496681e3067d5566b1699269ee322e4b5693bd112a3dc488c5943b20622e2ca2c8bb2f36049c22188b9116e0f0c7a79945116a639424c913f24ca650c45997671f3a4b8c3d985511f2a5562ca2c3c31176049c22188b7117222d4ca288bb116a22e445b9331327e22cc34294f2b28b1264ca08f9d1f424b8c3d985511f2a55644595767894e45baca1c127091a1514342971d3285639645d88b7091a0f0c2218f4f024e22e499884a731ca22dcbb388b8b1cb45bc45985450d0a6394ca1d26b2f264ba28b7d16508863d3ca7a979b024e123481092651cfa5fdc9c09009012a022cbc9820f22de5e5aaacc2170cea54f4bce9558b28364fc2fc88b30a8a42aac9fc48d07864b0c2218f4f29ea5e6c81092651cfa4834bfb85f9316e4e0480483ef07e250dc04a934eb27b22d42fc90e5116d3d468dd8f50b27733acc9cccc7326f335c98ed4092639649e6248faf324d4d161249344afc722f43a597e2b24f475cc9359359dea47848f35501a36e5402c99d0e11d3535a645c88b31ad2596ac98d52b1de564be67991b4ab9b1ba4bf553938a8e4e4a858c2391d014dfe2ae937ead035a048da51cfa39e42c4ae6546dad7a639c858d0b128d9649e8ef9926a64f22cc05f9326b24b46dcc925501aa023a6ac3cd2d730f1405662890152635421e96b9086b24f417cc93592da8ce46d466392e0b2572fdc45c91d32d764dcac94d1db18a2477c8e49927a3ca520c8db95b1324b3a6c6759500b247477ca4191e7a3ca56c48db8ceb1e3254068da90e0a34f469c6349500a35f319c8d751bda37a33a28cbd19719d1) (ReplayFast.packedGroup 6 0x22d4bfb8685276606ecba580a11d765ecc79688b9116a64f4bfb8bf7162a29047a88b1d16522cc47e58b512ace2b2456d91b10d0a295caca944b2376478c86398d12d4a2fb49018cc1239e46fc8e5992b28da31248ed91e127661944327901f0f5e19743d187c72e963aec9668ff50bf20284bd9987f20c6217c41a83ab0cfa1a1c66990731ce65ab4a598be328f2551c6198c3f2d5246748cd93bc9ce7193c32881bb11725d2c22082851ef25d3c76986b5240a454c6c58e7311923a74b37849b03e243a4be1836320455986ba580c90756028406393670bf2217c328864f203e20d432e81bb0cfa1a1475d8441050a1ebc1bd836b2cc25d84a3296ad21b2538c9329172a8cb193c3288f792e9e3b4c9029056acc320d4050987f21d2126cb3798c722f2603473896612be13cb622083c32af23cb29ded5b1235e33ac6639936a76719f43428ebb208e126c9db85d70e7e5d2c823849b01420eac09384410bf24ecc889980d10fe22142a890cd2f3a4ef406480c7206a43cc6da824725414ef642f96171fea1894a64c7af0dd23e8c73a9178b26f33046699073326d5fde45a85f92b3e22d433e86871172217c2fc96f7327a5fdc327865d203e5304b7394c9269a211445c987f11921ee48bc57f7916a19d4971587f90fe223cbdc593598a264d2b31d0071f6d64b680f8841299154b6a968cd6b247477ca4195b123d2648c8db8ce319ca3c64209882321c24f74c9651a7a33a56c4675931d19ae331c8d3991314ae22cc8d791a72cc6418ab2ccce329fe0f64bcac1fb2f2964f645e88b5117264f442f85f92cb14ad652092b51bcd64f645a993d186a22ec5fb88b9162a29047a88b1d2376478c86391bf15b61544c3f962b165263447e58b31239664ac7d397f719a6400c9de8c491f5e475c5a8956728ca417c8d988bb327a22d4c3f962b2fee4ef47d78c49186a2c545208f51163a46ec8f190c731a23f2c5948b3116a2559ca32905f237e472cc958fa723ae400c66988b91d9e2f8cc758c7329063aac8f298070ea64fbc52b9653187a3144a3396572a56466479f919d1592551ac03d7f719a664f480188bb116a61fcb1593bd1f5e312461a8b1514823d4458e91bb23c6431cc688fcb16522cc45a8956728ca417c8df91cb32563e9c8eb98eb18e6520c75591e51d9e2f8c56d98072fee334cc9e9003117622d4c3f962b277a3ebc6248c35162a29047a88b1d2376478c86398d11f962ca45988b512ace519482f91bf239664ac7d391d731d631cca418eab23ca3b3c5f1855111722b6c2fb86eb283a39dc56491b11c3630f462894672cae54ac8cc919d2a8e295c34293250af241b2c03cf7925c619d456491b11c3630f462894672cae54ac8cc919d2a8e5e7c52b51b391662954280933f0d0a3f6494991b32bb6601c5648be31c3616d461e967d18a258e4a508ef5234e3a847558f052cae54aaaa3cadb148246c47e58b29162a551aa95cceb199254ac7798fb121c23a6ac75d87f1d9e112445c962b116a64f4bfb981f11760a141c4902131560c04c758e8b0ea6464c94086b531f252d489e8e21093600d48048f49206a557473e58ebb1d622ec45a987f06020e24c5582851d9e112445c88651ef24b8c10b8fa50a02603c7a5902d1eba54fc92096ab1dee41548a94fa591721ba445a88bb2c5664f4bfb987f277a3b3c5f1830131d63ebc6248c35162a29047a88b1d2376478c86398d11f962ca45988b512ace519482f8adb1ef24b8c33a8ac92362386c61e8c511dea295caca8fa5233a46bcc28895d0d0e19bc45c88651e0e64f4bfb900319a6595c67588bb116a58ac9de8faf189230d458a8a411ea22c748dd91e3218e63447e58b2916622d44ab3946520be46fc8e5992b1f4e475c75588b910ca3cd441a98c332713c1e7ae953f1e0e1a1c4328551249e1e8c9db96ab2506556ac28cf7929e563ae45d8ecf116a22e42a885f70dd63e64a3c552da34e331a767d93d116a583445c4f07a76e5aac3e385d71e0d49e62a8941d1ef249e29dec8b910ca15443e693bd2bfe3b94767952d0d7263ac2eb861b276e6144c0d58eb91721ae444a87cd2b1e54b43a598eb0dca3de476f58eb917221942a891670f4618643d498eaafef22d42a888b92fee22cc34287d510be17e43749260afef22e4b1588b5303e126445d97f7218a5314bfe8adb14824c1c56491b1186a2c547a88b1d2376478c86398d11f962ca45988b512ace51947d78c4920be46fc8e5992b1f4e4764c9e987f26da31cca418eab17ee58345f18e1b187a3144a3392330d0a4edc52b81312b2a3e948ce91991992648480183fb1e0a33ac8bf91b9069a3d2474d8ea92736598c8709375297548ce45c88b530fe58ac45d97f7218a1d4c3aa9267303e1264a6297fd24661544a7991710376546cbdb4df199d64c72862c8b90dd222e4c9e88b530fe58ac9b688bb2fee154477387a90f6e1264c0f942931de1f4c8d6885f0bf220d441b83fb276e45c433798851f264312983c8b91e7e64f2bfbd62b117222d4c3f936d2729551eaca8fa4a6db1264c0f88bb24660a141c498ab26da408418083ab2a8e1124a7a916524ca43ec73e97f7006a40248b9930722e622ecc81978f227a37c490299190dca5292c8cd9031d0a22ec8b283ab06023de4c8c92e3042e5ef404593ab2bd6422a983d307067e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63fc82f9623187a314477a95b123d22fe4a2588b721923f2caca9651233a46bc6638cd725c246e498e8f1919c6339487088210822208c779907f234358147509196a99319bca648f329c0321fc70051eb861e43748f54faba11a64ea8f3cea32b7d531e2fc885b0daa4b3441a987d286e411c421867d1f2547c66698cc12b6247a47e58b2915b6290456491b1162a565484898f7187a3144a338cc719ae4b848dc931d1e32338c67290e1104210448f84e5b904247c64118ef32c0a41fcbe09196a27306ecb72960d1e1d3df67be88bcab8f2b6cae34df9948237e26f3cadb14822b248d88de6b1e763cc89c5721916a3de4b6158fb807663ea9c5c74b0fa261ec98586512dc146d6c2098333086524a7bec8b51efa52b4c1986ef1ef25bd2b72c5f9037640d4a1b8ebb0d0a5b947704e6d842e52e27bec8bd1efa2c545208f51163a58ac5948b3116a263f27bec8bd1efa22d42f3885b10561bbca5685510cea3de47364ed9a35a09546da4f7d916a2d447be4dcba002372c825d00120963b627bed55f1efa46d291bc48d246d43962a887d731ba62127bec5511efa19e432586810bf2216c2ea889721ca4e2cc0198330c4e22dc3778e752e42213c8f88e5b246e43f445d4e5b9cb6531a8dad44b148246ec58a91e31ea2470caaf90c72c16371c5fc96a5264217e409394ad21ca60cc89d8be32c461bbc5f595d91ef2480cc0191b50932648c84951b5a8962b6c5208ac92362557c66994ad30661bbc7bc98030aa217e48668cc123c2439489d812715923124679987b286e4b8c4598a571d760ecc05095952aca594461f96a918a246d48f38c732c5a1e4c0fd9383249e52247d591a11b2d424e2fc987b286e61669db88b2b2470fdc1fc83e6a6435af4c7390c9264146d66608cd3290656c475591e9236e3c6487091b525c2331cc91985928cd571e8f7990f2ba2642cb0295c7211e29b453594590b76424aa54d35f295239faa25d44b1179379e6f39313256937e64598a55267e37e27e6ca5731c23f345368a6b28b216ecb1c4dbb888205e401a97c72ad60a14c0690351b7636840e981cd1d023a8c7498247206e0f84abb902f0f7a5552714c5e32b3d383ec0c86b31c1d64f66248c3d18a2334c66096a9233a56c48f491b71d3643848da8ceb25c2338c6728cc70826208c9ee91aeae1315443d79708a89722e445a944b28e617e4c9e88b30a8a1a1485586510c9e3de480f86b51c5164f645c88b5289651cc2fc993d28ea19443278f79203e3d6c45c86570cba1ad4a474f5b8d6a38a2a3ac8b9116a611445c993d116a5d2c42f85f928965834a7993b70bae51d47ad812709f2189471a864125c6085c0bf90dd117213e442f96ab22a5523ea478e2f2539583624d9046a897512c45a90fd3279512ea2588b311725854c9e544b916a17e445c885f327a5d2ca2588872c1a22dc7609025116a22e4a25960d116e64f4ba585f91d82221c42f8ebb0d0a3d840dd86510c9e197484d901f089220d441b883d2e7a1264a8d94f51e1a5cb439c920b1d7e3de427f94b3256e4164bc797f721595cf645a867d1d7664f4b9e849b20dd5cf645a88b9327a0284ba581bb2e7a40cca6288732d565daa819c5f910be1944327901f106a20f441b9033111e3e4c3dc9178a04b40940dd86510c9e426c80f93fb0932546cc96873924163de49b784ff1dfe52cc95b91711c9a15e483a978f298564b6ba590250ca217e4327909b325a1264b0688b710be113c80f81bb0aa245c410b9049297a3de29fdc8b9234a4fec24d906ea7f740949fd80a111725d2c1d590250ca217e4327960d116e217c227901f106a06ec76094c50e8a21cc9a68dd72d560cfc9b7965d1ca213fc77f88112b5645c474195df0af215cc3f78783201241741c49054a7f717e445c885f0ca2193c80f8835106e4feca3d8f7926de224c44784ff22e2187cc42880522ce39a4ad5504981420eaca7a951b1d0a13fc9b38edb0c46577c0638d672382072482454bd8d6a52f2812c5f9286d5cb60dd951b1d76221c1d580a12e5a5314180830d1db64094742940f1ef23fcc6fb572d81420eacb96902521d13d86a25993d110e5ca2812c0a1204a3d82a25d44b116a17e4ae688b8a89722d4c9e944b117217e445b86d50f7a47449669517108653cc33e9047111e45e2b95d6ad1ef21ad4a5451798aa21cfc8bc57f7a40a4be2a25c8b50bf222e4a2594370c9e194480f885f106a64f4ba597f72e5630ccc9585f9286e06ec24c951b2e96526c093844107863b0ca7a80a10756217c2a8961522e2085cbce95792b7e3a04aef808128624994adc592b917264f445a91a5327a1cfc6608bf7162a29047a88b1d2376478c86398d116522cc47e58b512ace5a948df91cb325622e4a36993d116a17e4a1b92cd17c6576456d8ac92362386c5f5920323c230f46248c5119a65d2c1d5864f0ca2407c09385510f5e58543d18f471cf645c452b87c7042e19bcaa3908d2f3a5aa48ce906327795cae810972aa59b193c3288ed33031512e45c993d116a512cba587390cfa1a1c3428ebb0bf222e442f903f03761944327901f106a4b3406480c7239e526ca7a90faa59b028439c88b92f664b34796987f1fea57fcb9986b91ce22214bc651cf9dca5ccc2eb8491301a57c2a25d93d0e7e22d445c993d2fee4eccb3088b9327a) (ReplayFast.packedGroup 6 0x3da48b283af0aa2028418096e53046085c1078eb51d4a3aec1a08e6105824b3cbc1836b1f0950b645a864b0d024e848fd90990be63d72a38cf01079651c29f8cf7d116663f49f8944aa5a74084969547184fa5e6c1c4938b061651c29f8d79b088622d42a8848d27e21ce444a9733207e50b43ad87590eae06ec328864f1e4e37fc8109265271622dc707958d1e5e3a14bc8958109ce57c47fa98b50bae36c4c478f58a7e35e6c22188b50aa212349f883b3116a17e4bcd8443024e154413e824b1e02362c39f83cb086263a4ba595132bf23d34c0b86f10dde40247bc92e329e64334b0692fb1fda4eda9f8c8b72a260a4c81098df2dca49949f883cb21e659c487d930d063e449a9f8c3010142049c24683e306420c7418b96292ce24fc40f0914e9eb34b9c7ac538baf36499478095ef21e563f6c7e88bcb047049cc115495916603fca4a518f8c9e40fac9acc49187a480cc9a58fdb1fa22d42f186750aa2440c8b896f72b8b19f4343855111761ebc39f86750bc6216cb7098c51c024aa4735861522f963f645d8f7d289663f445995c5116a463c2a287af2715463e45a85450bf253d48c788b5078617e4342854504c2117c2218293074e10dc42d8ed702be4374a1b930b0c3e5f5c8358651100e52a445b518fa832463c328864f29255716b1588b5117663f445987af0a8e4e2c7e598fd14aa290458a8ac911664cfcae28b291bf23c5c7a88b1d2376478c86398d115b646c45a8959517da5eec62486850a8e22ec3d7873f186646fc8e594af1f4e33042fc8f8d10b65854a1b930b22e2477432896e10cf263143e48e01310a20e473a8d972a9a13d482558fdb1fa424c45a58fd9efa63f41e1944b08be110c45d88b52c0e1ebc2a890bb086e22eca25815f20f21ebc2a896072dde42eca9c50938c961a042fc9436a0f3581ca7a8443024e41e424c95f90de21bbc7bc982f3246424aa9cd6070786117c2218127112a40fcb9998c703764a8496195393246377c1f983f527a640240fd80512f6a5caca8682d4a0f30ebc1309078ac0f531439c956ea63f1c3438587a2b1fb22d445d98fd112a411c32786510e7238042fc966f10b61ebc2a898c52dc23e8c738876d27cd3e8e3e287cf0aa23cf4c4293138cfa45c2c7ed62b116a22ec39f8e010f5e29048dd8b1523c63d4486391bf163a63448e58b29166202847e58c4910b62b6c56491b11866512c2fc855116a263f4a578fa72626295caca8fa317da1b7ca8992c1106a61f489c91db10864c7cb0390af22e2372c10b8e8d23ce38b298fcc33162a29047a88b1d16622b6c5648b5131fa22ec98f873f0aa258743e394c6a63f4c7c61e8c5117f217e442d86df106a210cc3e873f0aa258743d78e012626295c66981271982512c82f91e11dea56c48478cd3198256c48f48551024e2b24619944b162a2b6c52086870cfa4cdcb5088c91cd6399cae388bb0f5e1bfc37e858522fa3efc75182172389571e5f095c7233a46bc6638cd725c246e498e8f1919c63394870882108224684779508fa2e253cc10b866f211e22ec3d7873f10b629b4b5085691126398c728907ea11f423c98792cb20e633acc9b8cc7235e4674ae38be10dfe1bf4a6a98c7039a368475198832c71423e6698cc12b6247a40938ac918662c54520908f233a46bc6638cd725c246e498e8f1919c63394870841310463bccb5991971d422f8437f86fd29aa631c0e68da11d46620ca7f4fa3a8963df45a88adb14822b248d888bb0e7e1ebc700931314ae56546198b151ea22c748dd91e3218e63448df91cb16522cc4c7e94af1f4e3f2c6248cd3198222dc5f190c917d65764bdd909131ee480c61e91e118a23e8c62e8c5f25aa581c3c1877d2c0a53fc8808bf92ca25aa48d34fa3998230cc58a8a411ea22c748dd91e3218e63448df91cb16522cc456d8ac923622d44c7e94af1f4e2f8caec8beb2f7622ec39f87af1c024c4c52b9595212263dc90191e11892365c2a885f9289622ec39f8e010f5e58543748fa31cf6512c45d873f0aa21ebc37487a30e1a33046698c49162a29047a88b1d2376478c86398d118662ca45988adb159246c47be8b5131fa2f8cc7f905f14ae56545f5909131ee30f46288ef52b6202848df91cb295e3e9caec91e11f5631cc89c88b731263f2c1d9885b1d76468c75d873f0aa21ebc37487a30fa61c342fc8fa30142624c9d9966130123b84887987f058647aca83849b2cde4f9c73896a0a347468c33e8ebb0e7e15443d786e90f461f4c3e380a119c633948468411110a59bc889849b2cc24d446da51a399d64c7466b8cc7235e46748d18aef261e185c9d988092cc2126c770910f23d643a27d5cb1514823d4458e91bb23c6431cc688c3316522cc45a898fd17c663fc82f8beb0aa217e445d87af0e7e334c66094832b6247c452b96151f1a463c7af930b2c4619443378679187a5b8462887c928ce3eaa73dc7a322e239ec38794c8a15f1a1c33e90aeb1071614723905ca9ab21c47c98e6725f1440639f87af262615442fc80a110b61ba48808fa30f4644e4386870f29aa3aec8b88e7b2991535605094d51b6a620cbf854d5ab660daca6a53138aa217e442d8f8d231e3d7c98586512dc263142cf87c92a9a39d4c424d9799a6330458a8a411ea22c748dd91e3218e63445948b3115b62b248d898fd17c6)) (q (ReplayFast.packedGroup 6 0x41ee94588b51efa392c2218127289663f4149848d2f360dfc1b983790aa241ec39f88b51c9637a4a9d98432e6619443ac96ed277222cc74299169bd322d4c81855106e60dfc2468e4b0886049c14992c307c6377c19094eb042e5db488286510c9e4644b7690091bd2361cc80842302f941eec6f907b24ca5be445a8551091a0c5c19095a729d6533c10b91050ca246447bc92672012139cc2491711d764d42b7cc3e307c243ccb91930d1d0240246e09603220a06ecb7c9190ac07085c33a817eadf35be40be8ea32c0559e624682170cea59e2b91c1fb01165c8c8c8960cb1f70b74c7d52ad89ce1bd49568f78a51722ec9458f7d116a392c093848d31fa512cc6f958d28360da4bcd837f20f649942a8844322da10b42fc96e53046085c7af917111663aec05095511cc23e128b6c42d2585506e45a8fd90bc6506aac6c8b50aa250b2945c8b51efa392c45d979b31fa512c44a928b116a3df47258127088622ec246958ca5173a1481a96ad1c960a4c212885b26be5e444598ff5075e408488f928b2be1563621683e3240a56343a5918eab1b5efc3288f792b1a6292ca0c64b0d0250daa80d1e925c254029eecc512b62338c67291e90826208c8db93dd32823a6aa0dc8bb091a22cc1d788b50cea0da41bf83790aa25b0ca0d9765229245b4aa481bb1bba561ac7ec8b5024e1ecc2a88fe531fa54cc342989b1ef23e7c7c4926b0eaa600ca818f872f8e3f14a7658fd916a1544a8998fc9f8b3a8c7e2910ab1fb295cc7e8c49148246ec58a91e31ea2431c5a8960b23862c747be980b15b62b248d88fcd295e110c0938c7319a63f2c66088bb186a12347d78fa723ae477cc5b8b292b2a2fb4960905f290656c48f4842d25860f8c7808ddf17c2475461e8c5128ce331c9708cd7237237c474d8ce51cb64382c5bc8b50aa250b2c7ed0c31169602e45a85511fb2178c881959f2dee1a1cc055471aa26154445a5587ab0e52526c3c8b300a2361c7e74ed187125d4a915d13f24555256a4a8ed11d013df6a258f7d28e263f4c5b944b1efa51c47fc98fcb16f62dc45b88b507861544a4488b3218655a2c5bc3c31e013fe69788293116a0f0c2fc845f0aa212342218ff9316e3d3c6b0903522de5edc7eb88b2a8e322f47be98fd28e24fc4a258f7d31fa22d4a38973729721d2cc21953b0fa219447e454b9916a3df4a2598fd0aa251c47ec829329720f2cbcd8443024e1a14246830131be3b6410b95cf268253acbc98f891cfa4ffc740950302fe35ec6e096cd06360f8276cd471116a154434285f922e14fc645a85511fb252241e5979b024e1234a3c82172682499473e92f31d0a22dc3d98fe52f3d51e645a86850bf245c2a44d79b0886049c45a8685091a17e41f1917123120924ae754b9af36110c09388b50d0a12342fc83e322e2092485595cf842e110c09381bb2b9e52e49ff9008ae6f0a4c2218127116a123445b98171dd2092c780838921e60f8418580852e6e36a4a44919125c551c652091bb162a478c7a890c716a2582c8e18b1d116a3df4c7e944b0aa251c42f1867522e21a045948b311f96559ca57868728f25bdc881980b17c62facbdd98e727e20f2445b827d25c606ec33e8ebb1db24ac49039493307d3b66c0b88b7088209f4459855101420ecc76c885b09362f8c5f588b718e6524c6ff8f732dce30d442294152d625074841870d32123fdc9f38e7926ad4ac6093848d25624e5c0ba9340a82b33046698c491f5e2f8c5f592c120be520cad895d923be22cc1d98c3d282a314470994672cb264eac05c67530164cb47b2941b0f663fa4c4f97051cd63bbcc1691f723e614a29f8c8b531fa1544a388f0127e222daa0acbe3116e5eec4598cd319823124aec92031f5e028462891df2906519cad88cc725c264dc16e9761282951e6a258f7d31fa51e4a38545f9d023d24a2f5479916a1544459829327e222dca3c980907920f2cc745809916e05cc9c353f1916a178c88196f7295551c67be98fd116a1544a388a5714822c547a88b1d16a22b6c56491b11f9a4fc461a98092f36110c093848d273a10bc12583e121be1d2ca9d98433082430ca49879b25da4ac4aaa80852321437ec7e8a5714822c547a88b1d16a22b6c56491b11f9a4fc461a9471273a092c7be9809084210c445a85f92376478c863960b0aa250b4aca8bed258231cc8e194af1f4e110c459848d198231247d790df23b6417c8ef948323e22f8c3d986df1fca4f3ca629703010a3f4c0dc93fd2b0e0e641cb82a7069650447a45703a5e643ccb8190ccb0133df4c7e8127270e4e7652091bb162a478c7a890c716a2582c5f08beb2f7622dc45a8c73238652bc7d38adb159246c4c7e8cc12c56430caca8c492bb247547d791df2406520c8f854719efa63f4bcd88b3289651c445b939d116a0a4c1e590fb0f66049c2a885f90862108436f91d130fa408442190f300ae4c34c0488950e96610cc2096e12f723e8cb898e7927cd602645a85f931be5b94c0495bb2b514e76c7e8f7d0886512c45a88b328e222dcbcd8551204249949ce962b116a123409383e3049248142fc8f6911660ebc05087b32dca608c10b90cd1d6a3aec36f8e61314a3de4bc884e71fea1604afa9782a73b3df4a25829331fa5e6c459962b204262dc2319265273a4fc445a848d024e110c1f182490bf2) (ReplayFast.packedGroup 6 0x480c61e948327ba64a2c70d3810a8e6384a0c93c7916a4f1cc3d4e5daaee3974a3f58e19efa4e042a38c7325162f8c52091bb162a46fc8f18f51218e4734a2588b721922fe48e98b1d15b622ec61a8fa716a23f645648f012362638445a87d10e964824a9d58e1b1c210b467958e1916e48dc669848d0496113c09383e119823ebc62491d723be2fe45f18b152c165644790905f324e520c67295b110421044a809605198e63848405381a702557c459944b236a4e046798a57251622dc8648be3148246ec58a91bf23c63d4486391cd163a3df456d8cc117f2474c6ff8ac92d2e22d4a658b512c56582c7e695952b222facb11965101425af490195d923c24b84b5482610932554ab54cc492d5222dc13d844f1982334cad891e9327a46dc6198e9b091a0c04a6997232d024382970d1b518924a2c5208b151ea22c746ff8a5715b62b24b4b8b511f9a588cb1595952ca230fc6288cc117c646ec8f190c72c16512c45b90c9237e47345fc91d32b225af4aec8beb24064784b548fcb1652532c13d844f117630d47d794d3246e467497054cba702295c56d8dff15925a5c94588b717c629048dd8b15237e478c7a890c7239a512c8648bf923a646d46248cf3163a33046398b512c56582c7e695952b222facb1196512d7a480ca6596a92bb24784663992132823e04c92594199a654026ffd3811bfe22d283cc6750aa23faca494dff8bce5bdc33a85511fd6216ca4994d6a07b193c328901ea36b4e048da88b4a37f478c8df53819efa512c9c0903d116637fc1bc956ea6cf4374af79366a07b512c9c08dff04c222cc94588b704fa22d422f956911765d2c81e9078a577154433a92bb2d8537fe94588b7270222d4a25827d0bf237fcca0992311660ebca9c4dff916a37fcc91d28b270222ec91b88b6a7033f2c7be9381094a129cc91916f16a222d494588b7289609f452b88b3162a0da41bf873f21fa2ca4c9b9101116e40849c551019866109488085f90aa2567cb7b91032b8944067008ac91bce4404ac1928b17c629048dd8b1523c63d44863960b1f962c745989567237e47349b98beb2f76639caec88b328960ecc6248cd314ae22dc8648cc115b62fe4b118f4d1b0e480c61e91e118a259448ce96a92b624b8462e92d520c65a2cb1699132a5964de45b844104fa091c16b912caa5b54b46f852e199a63304ad891e915b629048d78cc725c246e4c9b8e9b32264b2c8708ea132614e067be842d251622dc7be88b532461544a0c974b1166512c1d9844104fa10cc21285f90de21bbc7a68f792e424414c0182172a06603401a90353045648e7be842d251622dc78088baa2df4a2c7be88b5289645bcc9193810e7240fc3278651112a631c70097332cde216c2fc842d084a22cc1d784a5094e22dc220827d06d20dfc2a887af2e126314b708d871f46408c73893e7294e46443b48ea320b94e06c91928b116e512c45990212715648e8b78dff116945be9458f7d116e22ec2168f009bff1544c2098431bfd4a2e45e88b5251645bc1e18e4aa2df4a2c7be88b5289645bcc918e4aaecf1544b2559238932098445a845f324615143428127088653d4bb381bb0c96194432793810526129c25283a70bf245c410b97f525e23fecc6f97b6afeb22ec96697b522425fd4c2e91770922434c8298ea31c3e3a14ac492ef1e1e0f7cbae592388be126413088b5116655a4ab788bb298a648c0dd92cd0c961944327951b288a0a4c25384a52196546409b9704b24722ccab794c5093222d4c1781270886648c9db85f9286d5d760f483fca7035114a998f5caecf22d42a285f921555c16c2e93d2a2df22d472588b528964a2c8b7970508be110c2fc99410526049c39c88952ece151475988b32dfe0ebcc6381bb259a361c1f3992327020fccbae5767912a4a2ca25845f116a110c7be916f2e0a17e425284a70526049c39c97670d0a42ac8b881bb259a085cc6383e72d0a074abb3d44b116a4a2c8b797050bf2650414988b3075e54e2b42d7f507fe5a12bfac443024e0f9cbfa83f52f695fd609397f4ae0b430c45a516f91764a2c45a944b1c9645bc328864f2e0a4bc42fc97670a8a1a148b884431e9e573abb3c8b522de4a2c7be8e4b0ca2193cb8288bb2ece22ca8b7c8b522de15142fc90aaa2df4a2c45a8e4b117622cc8b786df317d4a2e7be88b51c9610b4945873f116a1544bac86510c9e3fa4a58943b1c0217e4c3e90e51ebd50ee9458f7d116a1544bac864f0ca23fa4a58864b259a06eca1d873f1c9663f41bc837306fe41eca25829311660284b7584250bf2216c41a987d1b0e210cb6d93d9318e126cb6b94071b6a5a4c80495491b463a629ecc8b51c960a4c96684251b0e17e445980a10c9606ec221812707c6377c80493d92322085c75195492b923984a4a56db8376110c45a92c32b86631c90296db09365354804866f288d3a6610b90d2add722d445980a10e7e15441bc837306fe392c25284a709d6178c33a96eb2b3e55248be86870cfa5eccaa885c5020e43a40828493118e3a6470088c8aeb35d6445a92e30cea3df472598032586110cc8e8ddf042e50ecc7e928b289622cc05093d89bd3480cc9e53d9916a10cc89c9822a8774a2c39f88b50aa241ecb7a86510c9e3fa4a1d88950f7a392c221876b0eda45647518523318e4f9c96193d92321))) (q (q (ReplayFast.packedGroup 6 0x2c745948b312ace2fac6009637187a314466091bb23c6431cc6891bf239a371cac893212bb2480c8f083d719c61244a3888b72c96334c39f988922d2085cc1b5169a05645a477a95b11be2335c66391af233a47bc78d95972d7e5a72ab5ce6d28e222dc2a281592ad61b7c45b556b8e7e5874700956b042e540c87290272f8e20e4c3e858d1eaa19646cd8efcaad760dca3853939cda056422188b711721ecc23381270a8a22ec2469393074e0a4c8b283011fb255acc8d98df2f2a48848b997c72a425d5cbaf9380a72739b445c88b70f6622ec24681270a8a4e4c7f286df312245ec77e8f8f232a5e5491581590886151445b907d314645842ce9272a45748ac742979ea8c322e40298daf1f3560de2fc8f5eaf4f22e4736846732360a4c1d381590886049c246916531be5e5491091732f8e5484bab97a6aad712340ac8443024e22e46d0902b2ad6488c0bf8e811bc60954bd25273af223de2854c64b21513e3e36f85451fca4e4c7c785930b2249ccc1b564b8a8e544a888d1111179641e32586832132180cc835111a8e23f8c45b55d198a2574498d591191761234045834d0602452aa38d47111793c2658a8a571e122c7459899112acd51c673688b91166016c52b8cd317f2330452091bb162a46fc8f1962b1652619c7e59471222233cc45a964b04f60ebca3088b91166592c1d794711cda58ac111805b112a597c45d8739318e40fc0939045201635bcbd4885b25195186b1a80a1275a2d44064960b2396371ca3088b92c6a3acc45983af00b64eb4c3196bf04464f74c4c8d6d1b4e5fc4ad3813329cd6266459822324d217bc45c83af00b64eb4050963504f66264bd48f2521ce5d84080825b10b611bc22d950f21f6572cb1794bf225151865648f09163a2cc4ab396a5264251840dd9035047e589412d8f0f31163d5cb068da705ba392c45d8c352c5a2f8cb118faf17d657641bf9934a8c3113c09388b911660ebc02d93ad04465884c31827b24d2426c6b6946101f6411482897f1092e12242eb951527c1426ec3188b92f52426c99d54bf892652fa805c44f024e22e41d7827b0446016cb2d819903f204b48059523226e37ccba3885b042a3c0c4088ecd1bb63d5c2379334acb73a04b2d9384a07f06ec81f528d9d9a0cdc946565f912a22e4459964b075e51c413d8e6d2c56088c125848d07124084b2f8127089e3ba47809497243644ac1f0963b2aaa0b6ca3b81bb036e40d4a8590471b9a451cb9a97a9025a5d32a3bc127091a0f8445983af0446016cba390452b523a0410a816d081e51dc237971aa7bb06ec7ee565fa222392c45a564ba22222d467988b928e24324b158fcb148246ec58a91e330ce2ca452b8bf9237e31cc2a88b512c16472c6e3964b116a4444b2f86f33065592e45d8c330e7e5064b258fa70de21bbc5f18f792b223f747908ac91e122c7459895672dea4f72b2fc48d28e2092c52091bb162a478cb159867237e2d44b0591cb1b8e31cc88888b519e622e48648e6d1166016c6698bf91982597cb1a844f279a2f8ca4b95912d7a37ec39f94c5186a510c7908d732ab137ee45c94712c5639b44599111116a1234b1a824b279a016c1d98dfb0446113ca4b9009024e0f8405085511b865e5497d81bb2209370ec4c965b0376493c6e153cd8aa24f3436f87b31fca1d5442d9886acbf51c412588b50aa222cc45c889521861d2c093844f2cbe5f94bca83b3112a1d2cbf294711cda22ccb1582231172016cc4c565b91723c947408dd92f4962666fd92691d014446a388e6d117222cc02d8467232a44441d795ed3132596a888c8b911660ecc45a85511172049c233827d1166088c02d8f9b2e2e0b74a018d73012a4444aeb8d9f270615442469275229a180c300882932114e0e45d873f2bf21bc437788292e1a3de424890cd27055cd645d973506123be2a38ce6d28e222d445b81591c9551c645a88b728e2392abead7d5117551c673688b91166088c02d846708864654a3883af0526536c7e7976d1b5e500c9d4989921f551c622188b91cda119c09388b30446016cb219471301615443d986df1f2a22ec7f293cf31224eb477e93b124ea365612a9544a4eb049c804940325f65e540dd91609df722ec7749752a88722e41d98dfb1ded5f56bea8249228d51ae3d986df28d63f94c488efca08b4114a219110a0fb085c9118d7b2c064d94910907d1df662e493a8d9506d6455a84dc25b2cfd50ce45d824b07c23c0c2ea94329d7b1ecc7f286df31223af29f0c85b27c25e92736ce6d11794e0680481c5317139b67369381116a1a147a5909b28964a2c7be93811cda22d43428fd90a8a4e1cada88b7089e049c7a588650a02129c25294f30bf2553421986512a623ad4a81901f042e580cbe38f9929ba36ec0d881ab269a1ad4942848328ed426ea7985f90ca2426a9c3c127116a151445b974b271222ec9c39479085659e2b4dc3a729365a6a736d381116a17e442d8e6d25163df445b938131c2512c45a85450d0a3f642fc8eb5042e53cc32881bb261656d42278127085a1094219938730ca4d94c1195bf09223a8c39f87af1cba5b82736d3c7105556d645b844f024e22d413d88bb071256d4774963b2ea64024c19991f104e53cc75a81bb1cd95d4e45d824b07123c04ba990f2a7bb330462491db23be334c5f18beb2c46) (ReplayFast.packedGroup 6 0xa3cbda901a9fc706ec855536b82aa4daab21d6431fc622dab21ce6d28e222ccb159288aecf1cfcbb35715a8e25c5491b88baae2b22f473688b92e2a22ec24694712c864bc445a81272e6217fcb3f8d690a8a4d0410b868522e135a60aa81571ad15cc645c88bb1ada35c4910812725e2014c236936b2e6215147638ebb1fb63ff4b0185f922e13f6e45c846d00a635b46b8922111763b1c75d92f126d65cc42a288b70bf24d7c8558eb52f3e573c7ed4ec78272065ab98c8b900a611b445983af21f60984b988ec71b223f0ab21c8b71cda22e4b8a80531ae235b445d947108da22d42a8964321861b7c09392211f2a4f3c13094c5225e0bbc6c690d509320ce4a35809f02fa58fcaab50d5916e1b7c42390d4ae2b5c54a38923711755c5645e9715116a151445d848d1eee022c0fd92fb23224d4a7bbcf771cda5c5445d9471117245d474098df1fc622da7bbd715116a22dc45d9471117239b47f187b304c23ddc1a686df22f6553a7bbc8b704c23ddc36f93cf22ea55147404ed5917211b402c82951da95c5645e8e6d116651c4b159288a037406cb8a8e80a8e32fe445c8e6d198229048dd8b1523c6334ca3890ff2192113ca6688b516a21514ad48b1d2f26431c8e1960b23a60e9cc8890fd16523f2c59895672d4a5af49478d6d1ade0b7401d91332a42216c2da8f9b244a426c10781b9117209ecb6a845b08de33cc01d82dd226616d442d8d6f1ada0e9c6248545089e085c10a917d2c923bc46c091d717c6534cbd696231fa2426c5f58c3325da64d418793a306ce461a947c8bd251e5ba40dd9802add339b4a3890ff117a5334bc99911117222d487e96e9251e120c244943919e643245fc8a4123762c548f18b512b52470c8e990c72c163f2c58e8b291662559cb5296bd18921234619932323b6618c80492d71982440c56492031cda43fcb749471299a644445a90fd251e120c24494391c95480e5f1962317d6480c39f91e1327a631cb28976322213e6e33a8d8122f950e6c3188b9074e09ec227812708ce05647ec991b2c3250e49129335244200d47cd97a5013206140c5825b1ed54a3eb7494cd1cda43fcbc99863117209ec45a991121fa40248648bf9148246ec58a91e316a251c4ad491c323a6431cb058fcb163a2ca459895672d4a5af41d3854525ae049c66081d3039606ec0dc81b72c1a4a3c0ac8fd925e54a3e67993dd15924a3c91280351db640d4c458dcd06325e94a838c330546565c5f196231e362fac8ee96511bd14bce979928eadd3085c45a983728e1440ea3888bd116a64442a291031fba17bc86d86512dd248d434597a2b223533473690ff30c622e4a3888bd116a151413d844f024e22ec125848d07120f84c88909f26c663ecbc49221069636a41a3840b1fbe48ec0e981bb27ba50e40ad90aaa47708540de923b1cc13f7e45a8fdf2432192c341922728715e4e45e88b52f2651c444a90470ca2193cb0d55a994823c4c7ec8ac8aa433f64a9752ad83761ef49569520af2722e487f94cd04f6113c09388bb071263ecbc9963b2b5222e487f8e6d28e2533445a8545320e09ec45d83890496113cc7d848d024e0f8410a9508ab5356a40dd96f4af2739b445c90ff299a51c445a8545320e22ec13d838931f6123445e8895089e049cbc98e6d117243fca669471116a1514c8388bb04f60e24c7d844f091a049c12583e1042a5422bc9d7932a1622ec24681272f2622e413d838931f6113c12583e11aee1024bea965b1e3a0e8c1d6836d207e4b74b3c550ba01256a4740922103764f74096922f02ee542c91390771d765d32b3cd7472a3d542645d848d0496618c8509363213e103c096840b037a0d1c198923b2a11641e45a99071179533645e94710a8e53349e39418a99b2d4445a8c7328e2334c5fc8cc1148246ec58a91bf23c622ec61a94cd18923ebcb3c8cf32ea22ca4c338fcb2c16472c6e38fa723ae477ca808c35148246ec58a91e328e222e487f88bd117659e4ba89867237e2d44b0591cb1b8e3e9c45a8f8d19e6113c09394cd0a8e31cc8648cd317f2330475e8fdd0cea17bc9ee8be30ca25e54ac8907928663c8441693df302a649c30a97db25da1602a80cac91e262c7459895672646417ca4195b12a02331c9598e4b2c455d4645a88bd112e4604ba890a8acf322ec736947121fe22d4780812702b259e4c1b54cd917a151c3a587d1241254eaa19ccf30a8e31cc45e8a4123763af45f19433299a2d4aa19d62d1176123461a88bd19a6330458a91bf23c63c448e98fa7324e3c84ac8960b30ce225ca1957a3917a151439f87af2f463804bad96e0af472214bd1571d90a25b9aa66d4cd2e3a1944c3b5111ab2e3c6a87fc8bd116e22d472590ff0e7e3804a3888b7222222d42a286df31ba3e343de842d083a10ccc1b98852a0620e4c3e97c7224a1964902991ca1ff22dc45a90ff1c955d1e0fb9746a1ff22dcbb688bb1cda51c445a90ff042e60dabc4c8bb06021234bc498251d0143fe8ca848d024e40740ac84431172119c9a0817f02f25e4cb7e90ff1bc65082888d471222206ecc3d5111917a22d445b8e4b1cda4b5c0939471116a151488888b71172119c3d9844302b24e4cb6396192c960e9c1498eaf32365e9c61994612ad6120c244944f18922fe45f090fd1f962d4458a8a41117239b4b638ac91e26)) (q (ReplayFast.packedGroup 6 0x3c0445d974b2cca57b492c80a10446113c24d960d037649a485f83e30e7e631a6cccd99248e3acc81e90429b3322cc05082232c6204b46eb92c71d0240d46cc823f032206141f181bf02fd3ace45980a104460eac92397b32aca056c75990cca03f39b47529767116a3c0445d974b307a599445995ed24b23b6c050822310b20eac22781270bde5bdc7ee81bb0c9e49a480f90bf106a0f8c72f861522fa22cc11183ab1d6615349a8934d22aa5a728bed74b0cea22cc0508223075645f4ae0969d09365ee4a60934c9fbb22cc05082232c1a3f746eb96311d6604b49a88e54accb22d47528f0121fa22eac1ecea51e0222d4bb391a51175463e8c7983cb1ef295cb1b98f72cca3c2cc6d50bf91660eac11f824721f650c485f50a3879622ec125848d088243ccab08085306a428c027957d21821e72a31c6750aa23faca31985327414bb64598551044622ec33a86f31e6e02149bd809d060a4bb4c1a99092ef25704a4552379cda5d9c75292372c2a1b5422781271f4222ec246824b07c2410c45a8545267a485e2278127242e22ec125848d304e4d8c8509229068e0d2c93b840b1fbe48ea768c8bb04963b4291bcea52ece39b445a92372e0622cc83487bd0daa113c0938ed3287e5f9c952904321124dbc7bc934d0dfe210c41c852120ca3fbcabb80a32c0643f470090470936224c11183ab1fe258c40c293aca0d31b542278127117612341c49069254a410c90b86ff2f124d8c0cc8ea32c063d4ab81ce6d11665c0cb159288ae0739b491b8ea5116657b4ba987bd02b2113c09388b52ece3b4cb8192171c9e0f241e590f321fa43ec743903501363b8c736923711663a94af69753116a5c0c0ac844f024e485cbb38ed30e722254b9d98c7208e153495681fb2012091cc5e97ae9dc70eac76d8ee3230e36b47fa8ea32c1a193c7bc936f212e139ca7e86590afd393e73681591d4a113c0939703242e5d9c91b88b32bda5d4c76988b510b2393c1d58efd116648dc73697671d4a22d4af6975302b2113c0939703242e216472786510a92645277ecefd0446378492c80a11db64b34b06922f2c623acca37522f91660284093960d22c243346eb96312c0648bc9988e809bc343f4ba94e4f8e7222547278de11dca631c2eb92c3301a1044c5e9067082640d41118e8f1d0637f4a399608ae075d9c99e88b49fcb19443a89118a46f22d475297672e9622ec91b8ea52ece22d4ba588bb0496123436998910f661544a9e8fe51f3a3e544598e6d2112110409390431e020f84b81976503764fb2b81d2172e0622ec125848d010a3f4c8a582a72b415c0e87997031d0a00d473f98131c923bdc20896d72b35636e58a8b291f96636a752c8bd1d4a22dcbb388b5314e5d9c45b88b5203a1b5492b501d9cda22dcbb38ea51f42407409388bb091a0f0c2308159088645949618ffb27825864c8d979707424a8a752c8bd1cda4074459962b25114a8e1ff88bb091a58649518ea52f2e3e14bc48daf2289636ec6d9582a03b22f4bb3901d116a1514936864f318149b645b926d3209407680e88bc9bbf112c1f183e71bbe102c740501da03a5d9c45b86d5306622d280ec8b3203a22dcbb38e6d116a363c7698223232a35ec093921102b20eac87b8edb2a0a06ec3258f7924d22164bc88ff5321a4eb4b1090fb27624834879954b20a237f474085d71b4e5f2c4045505a03a39b48ca950521ee3b6c45980a10756088c6c788b528b63acc87e960d28de58c2a2dce6d116e40746c78d7b2ece4844a82991528b6465487b8edb116602841d58159024e088c76988b5208e5834b6b96311dfa43340bf93311fd951bea379370a66306146cc545b9b1e43f445a59159166465487b99151db602841d58159024e088c3de88b51d0e1d1c290920d2dfa43ccc17945b2a965d0c8ac95c11b92569c1ad933126ed541645a88b72ece363c7699505116a383470386512f7d35ee45b9767267a22d29b8c12d26e15cee7bc96fe9b1f22ecbcd8e6d116640748ca90f71b1d4cc691096031c55407645b97671f4222f445b87b32ece1b4c73688b52e9615449e78f9d11763f943aa8f95091a42240939211203a4cc40dd93ed1dfa5cec91190351af650d2998c8b52ece484473688b70da6410c093974b11764cc47d793cf0eaa1ecc2a88fe51f3a3e5462494c5186a29048dd8b15237e2f845a88f11116631cc6698cc123c65d945648f13218e582c9b98fa70446475c8ef9695242222dc36990431f2a4112b4ad69520be520cad8964f116a3bf49089043024e4224ba588bb091a1544a2994552c0654dc6d09365245e488404294f904923ee41f1970f3211593e59497951e12593c9598cc719ae37c4b16972f27624eb2bb2c8bb091a22d42a887b304465d9433a925f31aa62e4b90917124d20284c1550459166016c093848d0eaa22d4822933b0c9659aa99dc8b300b649a49d68d9526755d9e45e97671cda22e4a3894192936506445c83a71cda51c445a97672e7e1514b8a88b50bf23f8ab8ace6d11725d9ca0c827b28e25c54b2191752de604e49b5549ba9363b5481a918d2d354dae24c9252ac8722d444c864b208d5cfeb9f88b2a83339b445a94712ece5c542a89419278e5cfc4595767917a22d445b97151cda22e4a38846d2ece590c13083a71daa04e48ba936b09323b6cbeb8d9d078a) (ReplayFast.packedGroup 6 0x13fcb5690a69c7f22d445e8551220a22ec81083012a7e5aecb4f944b2ade0e9cc0f886508925d9c71f96ad1e82126c787924924ca4ebcafb4e3faa7e22ec1c48301117a5a7ca2583a72d7609f44328449116a3ce4c27983926cd4bde78793d3025648da77fc6510c9e4944c0c50a7a14e3bfa91bd0212d7648dca9f529390ca22f4b4f944b2ece22d42a888b325261f54c2b980f0d0a140497b8e3f1176508cc6f8f3928924024748904d2f563dd2c7dd6bb07965274a9f838904960a14c7d92652bd242826f3ca411ea24a7cab38adb18922b246f3958331da314495e94831d56519cb2b97c123b5508e24d849910ca597445987d50a8e140471f92f72846173c81c4d639ac65a74b178edab0af22f439f8887247a615ca1e51dba3b647a48dc90e11d353bceb4f88bc9f67224c7d9579faf325814a24849b2f3d43868708ef319ce400c8cb56d3ada63d346da56d391720144b695011a0224be474154579166151c37494572bc2576c9b4875330d5400e8018cc0b0f361e475b50b398923ebc85990c92d79632645e98c92bc55aee45a96bb2ece60ccc8f88bd0de21bbc7bc87fb0fee5da47bf511b8f9e446a6f5c35520115aeeb4f88bca1672fdc45c90b32d7a5aec96c52c987664e6415f984e9d631d4c3aa87931d6151466ca8ef6b1db63b4a2851d9a3b24b246f55409ab6250248db992f3265567e45a85ef2b3d58ce80496332b6d4be697c88baa023404445d52f98d461df497c5879a37661e47a851b999da46e2779cced1de564be675992ea3b7332466b51b799e646da6f5cdeb23b55af6b5e91d6a16737ac8eb51d99bd647628d5d1ab216558deb1b8c3ea5774aec45a5937b26e5bc2c50cd773141504ec9b9412ad1f5a3c459557f88be55fac1bd8371169380670088bca6ff1b849bf4f2b9e5622d2774cee9116d5846b0888b69ac7358c87b5781ac765dfc7404df59bea5e0409081d2b043138427898209df722f443e88912229609e04a81fb2bbf63d4aef5615906e585291bd2652bed585642998c4abef4084afb5367b1563bda774c2871dd1521611e9484b193154432898c8a10f421c7a8556faade0c3c1d980a126cd55b6a978e809d4b22ec18098349c33173c4328e191c2a4aaca11849b2d5538466248faf20bd3d067a091191c223d7284aca411166295499f9094a0b7312482d553faa7e3a9445e88b50aa2191cab6553f916e538445a4e0d9c1a381ca9f590b8446500a9afc83f26bd643e45e8895110e1ce4bdc548586125212867c8bb110e433a790cf2131fe643cc8596052c4d61168d58b30a58f126c19c579f9c763d02762cc491f5e3b129afd35f2f3e1b748e84f179f963c5a94ac8b30fa24a52abfc85b2afd494e6b69252aecf5d9c45e52539aea494c48592c6aecf5d9cc229615246e609cbb38efb10b23a9445d824b091a4e2476898451cda3c0472988b50a8a534c3798dcf268e535c08f921707c1534e45d824b091a534c850812507c25df49b14f019e0222eac13c8bb091a4e24c228ea51cda609c45a8545024e48a47ef4e539ffa394a77dd3891d4a48dc1428efaa7134e24c2296152ecd4e26c22976727123a9445d824b091a53c4c2292372ece0f247b797cca7134e2445a54f1b08a5d9cb0a8ea51e0222eac22ce6d1166611494488b50c9653c2c22d8451cda3a9445993952bda60f42278127116a48dcbb3975321fa3f9445980a104460eacaf6844f024e056414283c9079654bc879842d206a3b6c87d944d0aa248749348ea3234a0e141c790bf23825364ad696032bf53f967f28e6f248e3acc0ad985e9cdf21640508223075639bc05082231d1235ac0db8dab2c5e490c7b5849b2c1a07ec123865130c21d1435a98c71af939be76d8e6f09365834327865130c2382c3a298c710b2411cbf28f791d161ad494294311af939be8748e6f2a0d35f66be88109fcb1ce444a8fe50bf2463aba9ce6d1d4a22cc9ca95ed246e611422781272ece22ecba9848d04960f849b18e6d1d4a4e54bb388b32bda5d4c45a93a10dd21d4c3aa9088a6c722ec246982706960d1c9b1838904961ba472995732086415c8959277214237bc91d5845b08a39b445997671d4a22d4c1e93951fd657b41d591a510b23f742f786752bda0f241e590f321f63b6ca268ea31d3e1854af34fdda9ae1bb43738f792c1a58bc76d8fdcb08b39b4bb38ea5116a4e5487e8feb916657b4ba988590dd2535a9caccd3307a22d491b8be32ece31ccba58551272a3facc2288b50aa250b2c22d8451982312445d8faf186a29048dd8b15237e478c5648f13218e473458e98d126e63e9c8eb91df1cda22cc1118fcb16523a94227848d024e092c1f08a572ece0564a978b511e122facc7f905f290656c4a318df119ae10842178cc7256663dc600909117ee560c1d9805b212a5c64a2c97ef1e4a376416a546391761234b16946301160d348a6953ca8c722ec2468ce52c5a104c04598349fd75d9c45a974b1176154445992371d4a39b433a977d1fd6518c7438e8525d648b47ae95629d0f5d9c45a983d1166028433a85511cda3a94ba588bb1fd60f2cbcd82230496123491b90f32ac240d4743913f1fa649a4ad7956325da428c3a99278b07b22ccbb388b51d4a3c0445d974b307a0eac73695ed089e049cb3292591db6407c6cc8e6d2ece3a9445988b5024e)))) (q (q (q (ReplayFast.packedGroup 6 0x5a7c45e56d3814222e41d996d29fb322cc7ec933f2c5622f299fc8b3267e295452091bb210e46a456491ab2b2e6334a9f96df117243245fc8b291f96611485a91cb1b8e59ac58a90951e2e5a94b0190b316a256547f393b51c225b7c5fc8fe7117222f4a9f88b51f5e22cc2a3976721923124b5d987b26be60dc0dd98172ca2085cb1b902d18a23b1475598f1205a5b7c45c96bb302e17e445e97672a7e09f41d3838931be51247a1960128ba126c74794f727d2608492558f198e66324a33905b31e2049c8ed97951e46334ab01c8b3117a59acbb388bb0f5e1cfc44388b52e525ee432786511c02224c45a85470bf260dcb0a96e10f926212b35d69f11795b7e45a88bd2dbe4e843aa87530c9659aab6fc8bd2d3e5d9c45a96df116a22f4b0186510c9e56bc8df981f044606ec93495ed25120284b4f974b11765aeca9f952f08925d9c2a88eff22fe0c0ca6283052a7a4f54c778e650f6e481c3e9962f09365ee4248977f1d0209149bd8ea32cc65aeca9f84490392071491180352df9598e0fa85d70266598c7db8f372cf65f22b17c0a104465aeca9f962f1b6a46b479b9770a2ff5aeca9f91bf2a5e5d2c45d981f0446580c0dd92691e9222d445e86510c9e56bcaf6844922fe40acb5d81592a7e112445a8551117a0e6490383971fc26424a6c96c0a057092ca5a5603a37e5aeca9f8449116a1544b01902b042e4412b01d81f014246fc111974b11765aec0ac953f0892580cc38962f2c6255840c491ecac074b8cb5d953f237e54bcba588bb1e92607c05092890446056422488b52c06219445d8f49117a5a7cbb388b50aa254fc24d98391e82421437591fb2ef218748b15603ac6245fc0c496030382070cc1a517f8142088c45d90d722fe36d487481f10312065489a8d7f076e0e94c2655eda37e607c111974b11765aeca9f952f071257b4c559367037649a4bf88f491d0204cc9229430a6cf54fc8df981f2e965aeca97844926ce615c815536791760e2418093671e9260e49f2581f917a5a7cba588bb237e5aeca9f952f2ece22d42a888b30faa607cba588bb237e5aeca9f952f08920e24c55900928be40ac0969857037649a475d88b30faa22f4b4f9767116a508c7ba545fad7654fc8df952f2e9622ec1c498ab20120c0445987d5117a5a7cbb388b50aa24d9c7a48e81092223b4a5a8e8f0132517c902980f24a6126c24c911d2f72193c32887932e9e13f475c8ebb0cb6490cbf69338b03f603c432981f0d0a1404a11954324fa193c32890092b5e4f54a6283492ee5550e45987d5116a1544aa1938d25c647d42b8909cb0af085c45a855122095d2eb5d953f237e54bc45e969f2ece22d4ba5873f3022615c74b81bb1ac622ca8dfca41237622f4b4f8b1523c6619c8df8b512c16472c7e58b2915923c4c94f9567295e5d9c45a85511892512cc0f929318e65d2c45d8c351f5e5c2c7a5956919a64b240dd864f0ca23bfcad78be331fe3b9c6bb979903f240b410b98370bf2474452b94470fee379c24d8e3b2c893b9e45e969f2ece22d4a25886525265d2c45d92c91dfe3ce40dd953f2d7609f422485511dce5974a62953d2f72481c2489780acbb22f445a969f28964a4cba588bb1e9655a443297671dce59749648eff1e723d2461a8b511f962ca458a8a4115923c4c94f95672376478cc33960b17c663fc0dd8cd3076646fc8e594af18923ebcb858c732f96413cad392ab04aa42dc74096051bce59f40708a569dcf22f445a92932e9630d45a88fcb16525a7c58a8a4115923c4c94f95672376478cc33960b2ece4b2477f8be331fe193c32895af289622ec7a5956919a60ecc8df91cb295e31247d7970b18e6607c43285510936224c4478873235a3b9c9bc8e651d9a1edc52b97a1255642dc6f352c9916a22f4b4f944b25265d2c45d8f4b2ad2334c52091bb162a478cc3391bf16a2582c8e58fcb16522b24789929f2ace52bc6248c351f5e5c2c639981f10ca5d9c2a89105042e4b2443286d32fb23e7492898910f8e1c34c0c967b0ba22032964cbe3259263fc7488d772f3207e4816980f14ae379c5368a6b322659142dd93552ffe53cc2eb849b269d4b2645a88bd0aa2441410b83b31176607c432953f1e724b24c38983928a2493a964c3b32a7e5aec13e8449117a5a7c96491ad0606531412a82b924825e3cb23945c9e9722f445a929311663d2c3429456a52754fcb5d88bd2d3e512c13e88b5303e219422497670aa24a4c71f953f2d7622f4b4f944b252655bc13e88b5303e219422497670aa21ebc39f9811247a221c98f8e970376193c3288f7930324aacad7926709fe3e64bf695df304e07e4792900f2f1e0d8c80893e49c7f22ec1c4916531be38fc0dd864f0ca256bc77f8f3920123864816820f25ee125c24993352f1e44b4be392052e9e17dc73b4e19917a22d4b4f97671dfe194432788bb1c3222d445e86510c9e0c04b4f944b2d7654fc2249767093621ccb5592c92d5a4f1270cc8bd2a7e5aecb4f944b2ade2194bb3965d2b5e22ec1808e1931be45941c483a704fa112445a85511e72613c9b38e81092e124c2488e8f2cfa03ec07e90312f723a0cbe387531eba13cc93d4e3faa7e22ec1c496bb117a5a7ca25956f116a607c43284492ece154488282171c7e40b40db92371d1608f4787849b249e38347a0879324ce) (ReplayFast.packedGroup 6 0x40b4b008f25310255c27cbc8bd2dbe5d9ca9d8f792fc6643c3289267112a1d2c88a8883092254fc45d83890376154488d944b08920a147cb88bd2fc6512c90387b32a7e0a143d788bb2dbe55fc7048e070aa217dc7cc9491075e1e2488d9767112a3ad433e928327ce3b3488f8ff529664e5a7cbceb50cfa3e5cbbf86e11c4656ccb1d9601317662d27cbc7a30f8a3e5c3b693e6aaff22d42a896df22365f8ca25846308be54fc1429767117a643ca9d88950e9622ec0dd864f0ca255fc88a916507121244441977f1c2e0ebc71597b12c663de493397df1bea5b7cbb388bd2a763de432892670e96225488a88831df6193c2a8911b1d6a19f47218f3d0f5258544644f3d917a5b7cbb3874b112a44544418efb0f46585479e4df5842e19bc6fa96010f663fa4ab887a31fea1f14b928f971d9a4f9a721c7891c46390ab19d7e32896117c45a97672dbe643c45d953b037622f43a58895222a1244bbf88832a7e0e248b286510c9e154488d846308920a1470597750d6e58ecb00963331f24f9cacec2172c5256748038ea31c4938aebf1944b08be22d4bb396df321e22eca9d81bb117a1d2c44a911509225dfca9f838922ca15442318449050a38ac45e96df2ece54ec328864f0aa25dd4b5397f89c5758ecb009633042e58a47518e2b1c4e1e2493d86b731f2629293dc6510c9e3de4270927a9c2f1544bb38e172529524645a88b329225384bb35491afc6512cb6f87d12a7e0a142a39767117a643cc07874b11765244a0584912efe580410b9836a65322dc01e988d20be084c224815903064884c079328a2ef5d9cc4688b522ee4fcc0af931126024cf445c5177aece110c09388b522ee22f4b339767311a22d445e98af300619443278fe9091a22ec89887ab08863f1c769933311663de49fc90f901423a146e995c31bb2379419d849b318d599e45c93011ba6599c45c83a71b2a0954a9f90050886049c45a829322ee448442d8d752a7e084c45b8429278662cc9888491305e1234c6397330376191c45d849b0f56590490298b104764cbcaa095f09ba75d9cc4688b5117a62bcc0186510c9e3fa40dd848d117644c4ade87ab0922084c9028dd30476377499790d3254e5d9c10988b5117a62bc24688bb226256f4c0181bb311a1eac2489205265e434c11d8db72be255040f09733074e62c2953c8b91f8e4a9c99988b327f243e46b380a106760784af858af8886049cc5792c29b6f4014bb353f3aece401487953018886049c109829302be4c0491880312622031445981830bc64bfc34293f2ac4b22f480292c52b4a110c10995bf1d023a8c9979361240a3a1487996252b8636dcaf84d678106359a85ed29929ba00fca205855824e3baca8f54fba9f63774c2a4fb390c63eca9a3c8b7072239f49a38033217940563a588bca68b4d1445d54298e965242a13d6df2a7e1bcc13e942728515c5eb8b8f30a28322f488a91130376126c44b9252a90f00fc01e9486a5334a64a6e52e5a5ca3a0c2e79140a30322f444b9180a0c7021cc5954e9917a1d543289118a50f046c94380daa5eb0a740b192f4a9a3534445a578f8bc65e3aae8c03f04265744a74578f8bf65ae27ddc449007a05daa20c44328815d9ebf19766ad8b5b1445a5295a52a5ec2bf1d7e32dbd3e66a9f96bb04fa5b7c3e695af1f3213fc7dd82df2f1d4a56b6f88b30d0a4a5270bd6df1166151470b57b1af625b7aae8c91102ed417eb4f88bcb1ff4b6462498fea7e73fd49f953338f561d2c9fc93329c2b04ac9e958ffb1fe385482f51c981425dbac79c03d089e429412398f2a0bf312461988bb20be4724ae89062b1ff30ccc7f92d9186622ec82f91c9202a4002c59c443024e62cc9615399a732096c81d56af91661f54b574f1f98923ebc78f4ddf9bbe5a22b6fd6df2a7e22e47ec962b07665aec13e84672daa3d34804805b0446500c45e933f116a022c24692fb23224b8ab15c8bd2c563bccbb388b5117a46c42f18fb52dee48fa8d8cadb14822b248d896df17f22d44c3c8f511fb24cfc7798b15218e582c594929f1f96559cb529767117222d4b5d953f2ad24324a708be3302e4b649da8e112c6e3b148e18c492dbe54fc45c90c9267e22d47ec88bd2d7655a45a88ef3162a5d9c56d8a41159246c4a7098171ea22ca494f8fcb2ace2fe45f192d92c6e31440508faf28ce46bc639838931be4024bcf8f1b2ca2467461a873f22723a5c97b51c3a67e54fcb6f88b921922fe45a88a4115b661e47a88fd91de62c54863960b16524a7c7e595672d4a5d9c45a94e117c64b649da8e1118923ebc8e191d32d7a5aecab48cd31d56595c8ed949d091a416c7ec933f1de6049cb6f88b92d765274bb388b529c2605c2fc855115b6290456491b1162a2d44a9f83b304fa3c6caca979914ae3d24855980f1ebe5e5410b95cf29d6580412a83132b4d416eb28905b2dbe22e499f96bb293a3f647799767116a5384c0b88bd01421cfcc6491391d2e408477492372e52512282dd05b18e6408491b96e531f55ca687995e9a4ca57a297bd2f728915e7ec6f8301117a5e64bcf939b1e92022ca7d5637917222f498d9637186a594444398c91e36637cbcf533f917622f445a933f2ece221c39f97292f7238043278651112622d42a888bb0e7e1ebc42d85f92c2a6314b7096751cce6214989935aa67f)) (q (ReplayFast.packedGroup 6 0x3a04129988929314a5e94b9309072222dcc0c9532a52f5f8c10983ab2b7e1cfc18697e3311a45dc12987ab1fd24a5c86794b126ee1dacad35533aa664c9c45c4d6b861a35ac74597e3200a02841d580bf117a06ec9cc88bd0e7e3caa9ccc8bb223a3cac3a587550f1e1e54be891ad2732499c7668dc91172585c93f88651ecd5d261d597e3017e22f4ab9849101425fa422194fb0e7e222c1099177200a049c775939f2e923fd4bf188bd2fd253ec4458127200a45dc109873f0142124405f90612dba5c7c80481bb036e072c75180871d0249bc7de87ab2e8600c406990352aa23a2c9075743afc64184ba18127301a5e3c7d691170c163ccaba1c1270426110c76d83c92e864b0c9028dc102ee178c93891f9222e1e5c7e04fbd824e084c22188b72c2200f4bc792651f7a060aba4cf4321e64a84ba48e8b061a58446e487ab278a06ec48b81cb1d46021c6ea93f51f52089c07a944aa78b049c109958b01425c7c7ff93d101ea3a8c078915903ba4f1496d5749824e084c81a971f1ffe57c407a81d901e1512ea258f309bab3754ba4539fafc63bac093900522ee084c22180a1075602fcab98ebb0d0a4e7cbd995511d025c7c80481bb0396035406998052fc60f24c6584a728956016932983b276e126cbf2520fa41e5d227e0c61122493b6e0938213088649947d681830bc63ef60d38f32a4df5b74bf1821322ee4024b8f81b703763fd480281e324de049cbf1821303963a8c802958b0e7e110c05083ab0f563ef4a6f903b21e63b6c787825b278a45627ded7e3200a3ef47e0830d300a5d0a7e0ce291f5949be45b927f007a49bc2a88fc0a78b1ddc1a256ddafc6049c10984431c5255d2a7dc8bd2fc622ec248969f2b155fa624880bf1112579444388bb04260e3418094ef2fd253ecb6e544b8886048c88984911bbe0f9ab61d2c3024e110c10995251d0237040c181772eee5b0a7a1c15f018a4bfa718c68510be17e47185529aa523ca2830c8bd2fc65b14109815920c23d0c45d873f2896124479593c52d8a48c4bf18f4311761cfca2584911e563a5cb3981211faa5c44a009329116559ce91896732fc63d0c45d873f289612447958e9724a63a249d397272ce65f8c7448f4311761cfc74b93a7289612446b8988d2baa629c1aa97cf11715c9e74097272d8e22e4c53812726514f168bb93c5024e110cc0195a52cda488474596112856060c3288f792d8e56fc06780d324be22e49bf968eae4f084c0ac9726a8973d0c45d90611d12512cb6297e3200a55cc109812708865bf4879942b3022552c8a4544b9e8622ecb6297e3200a4184109815922ee512c09384432dfa245c0e5942b2c22021c740966d2fe65b1c06780d31172629cb474f2b8376444a8a4c1bb2e3d52d609381ca9e875b14bf18213011a53aabe8c68523f65f42814c1d52052046c7a48f431cfa3724a5a5231afc648c445d8e8922925f8c91888bb071a3a247959344a29322cc24696c5042622ec046838d017e4c248a48f49024253ba9a2c21302b2049c2219345247205fa795c64b1e5548c639f9180a0c35f8c83088b3246222e4b6281272652629cc6c88ba9d135f8cb6282131e3a0dbc1bd8301117a22ec744923125ea50d445c855f2e826234c07932902423694740849122813a2678e88bd23020c0445d830d2fc6084c0ac8edb206a3a24099811b278a5e1474b865121ae22cc99498a71fd222e422196c7107e521c0bc5673afc659cc0db81b92da2536cc8188bca9b75f8cb39980f29b55b4645b980f2c2200f4b6853c5afc65b141099177024e110cb7e942b010656fabefc6b92fc622f4a9d874b2fbe193c3288f79278a4a0493f5673ad8a5f8cb39944b024e636424888bb0e6a5ccab39d6730dd25474bf194692ada5dd4a4086012a22180ca12556d8426056445b956d02424f6aab6c8b7311a55b2a8ed7e32d8a5692b39d7e32ce6536e45c846711664c9c05f94db00b6088ca8e9402ace75f8cb62855f024e63649949673117550a6a1488bcaf7335d46d2544bafc65b141099177024e110ca15971eafc754fcb6f97e32ece0a1422488bd112a1d2ca258159116a643ca9d984329d25ee445d81bb09220e24bbf93431f92119c0ac874b08925f7cc8195af1ef256ccb1d928124423a04895812d05be5f4cac94fc99f92119c14283af29b64fac02d822305ba500a7e4c8b30fa23f24b1d925b116617e47af5343aece22f4b6f88950e9622d4bdc8491321e22ecbf1953b03764d0cbbf953f071253a4c21855128960564224828511725f7cc8195af1ef261a474592811c4244f401a938f2dbe5d9cc87830111754e3e9c78f6b2a7e22ec1c4913d2f8e38849c78e8124b63a44bbd4f6b9d0222cc096822301423daaac9d5931165512e45a97e3289622f4bb396df2a7e54ec3278651321e22ec88d94f5290a57bcbfc92d3292157bebf1944b2a7e5b7cbb3990f1176446ca4294f52a7606ec45e88950e964454248838908920a14ad9963b201258a404292651cfa57bca48511badbe5d9cc8788bb2fc654ec0dd88bd112a1d2c88a84912efe220ca9f83890ca2193c2a8911b28961124142957f1c165dd435b95b32c765804c7c93e720125672abfd6df2ece643c45d97e32a7606ec45e88950e964454248977f2a7e0e24328957f28960a147bc97df24ce52447cb83af042e) (ReplayFast.packedGroup 6 0xdc9869265279639f47148eecaf0f084c0909787248253ba8b8d41711661a142af88b922e24544a0b88b320c222e4342855f2d5e576c70e8e30a2a31ba445988b90a021f548a891671cae38ca8b8c85f1171630632798c0a61b057c986586da82e22cc75c87ab30da22e41d386850abe5d2405197e3024e17e485591711c6e193c9df94cf258e631a8cfd4eb0bf2467aa0bd41711795dde45e94179d72505cade81272fc6084cbbb84431d2a1244bf4939f22ee4d948049263010e52d2931ceb9282e498cade97e31d2a5fa48bb8491273e38e48c5812704265ddc1b48443017e55cc830971f1d0206ec0db92a1079243cc01892ff1fea3b6a9b2c2131c524d92950c4912fc6084c05f92a125d25b0c902927123f200fc01e878b0f2e4492bbbd4172eee221c74a5777a82e5f8c71c8eb924c656f48c592652c221eac093821308565ddc2528373094e110c05f9749014645dc6e485630dc21e8c2cd8e0523f606eca8f8fc31fea53f28fdc1272fc602fc75c9749014647ecc178ebb2586360c9a596c91bbd372675c941724c65f8c71c918b24ca3a2c093842b08863de4c1783e31b925bfcc4a9506aa3f03d407c8f312e3e56fca8f84911d46102c90095c2a4c738e4a0b8eb92e9255ccbf19263072222dc9c8855f0b3658729c8d4171d7256f4bf18e952fd212449cf83ab024e084c05f974901464e4448b81cb01aa3ea493790f0a723505c75c95bd2fc63a54bf4917709224e7c1d58213017e5c7c9c896dd1f5138167028e032d0d38e6a0b8e3911163a5271cd7e3024e110c1099417017e3ae4ba480a32ae641841878e391ba243cc8c0926500624bfcafe931110b6060c7fa85e30c66189431185d71d7658c424d906f2fca631c8bb971e9c735f8c75c9417024e110c10985f91c7245dc86e8e9509224e7c6d081bb286d36866d0959f25d138e6a0b88871d29505eb4f97e3042622ec04694ea9d735f8c75c88bd0e7e505a75cc8bd2fc63ae405f97491c721e5478e80a30e7e1d4c3a588bb24ce0e341d590992fa2441475d86812aa25dbc07b94fb2c3e35ac798911d26053ae64598eb92fa222f275cd7491c725f8c45e88b30d0a1e4c3ca878f0ea6193c7bc94dd09f615bc75c5749917a5d24831864f303a1e3c8208f5cb03b5f8c45e90630c8e084c328864f03765d24c0e88b911661a142af957321d222ecad18d6f1aee5e1c0fc812101063ffc248932f2fc622f483186470426568cbc38ea321d204840dd81f91ffe12448ae8e9111765d2445986850abe62a4b0787890f0e410497e910d1ef2391c72c916aa65f4cbcbf187870f56549c883961107b63fd493295d31e8639f2997d32f240a589493f55a3a1d222ecbf188bd20c6084c328864f20c25d24c0e88b911661a142af95a3074e4a646ba8e93311a45dc12a87ab1fd262a480990cf257e52c41aa95a721ba15d4a3d94dd293e200c2b58f29024e4424b5c915f25ce4aba94cc8bd20c6191cbf190e911764014ba4981d11720e9c10986510c9e06ec4599573250e1eacad28e8125321244980844327a2049c77594cf21e63a8c7ff97472f6a456422b846330aa6174b7d92132d194a668309749303a22e41d397e3006e3a3445e90630c9e19447f4900521d222ec10988b30d0a110c09394cf2aea216c2f1929921da4b7cb5186991d0639147df54cf9fd2533c12d9265217955d60bb95752ea94a1e45e8647037622dc2248391007a569480755a3afc622f483186470426194432781bb2e92607445c88b30d0a157c3e896ed2082443445b8f7908920e4401e8e8b201e021cad18109250d43a683197e32fba22f2984d77f2c01418eba488b30abe1a14a68558b8922562c093931111764efc879888720c55d26050974907565f8c05f88bd042635ac74a88bb071a0c040469309282e43a43a9874b0eaa1e54be892672c3e4414b5b90091d761a04b9c955123923a0407b911d260543a6ba49112a60702fc109838d011a4c241d59303094e0c048029265014243a49f29035069600c480c86751b71505e45d97dd11793a56bf190051ad6499410983ab017e22f4ab9873f2b7a444c795864b0c9e194474a9417117a0eacbf190051ad61cfcade91131e563a54328864f0426028405f8fe927ee3a1476993d71172445481d94cf0936046c19d9507235a07541b18fbf261237aa742c8bd0e7e0eacbf190051ad656f48898f2b1d2a4fdc328864f042602847bc93f924ce3a1473e811b03aa507cb569532a83f40248bb941f1d2e375c18084e71f7e43bc1aa96911171505e45b8449072200f4a929417116e00f42248f2b117a382cba791151172126c81d900f03f23852a0bcf791d0a39f4a0b940d1b6636fcc4493d29d2b194432792652fc6084c05f9205315249fc8bb8fe90d32110c09390bd2b4a3de47428e7d2be24fccae98fed1e623a5492e4d6bafc622f47458d6b21621cfc889864f0ca23de494b8ea3011a47fc745926727f20c34ab997e3240a49fc7f483c922b641c476688b92b561be487751ffa3fe5842858cd6b061a5f8c802821301420eac05f88bd11760e34046979b261242c445d8d651d161d2c3aa87951d4e499c80490290c8e61ccc7a978aa163444cbc38f49257242c48a152978e7e3a2cbf18213017e191c32786512f0e3de49fc9267252e084c05083ab017e0e349848f492572))) (q (q (ReplayFast.packedGroup 6 0x544c45d96df2fba403cbb6951311765b7c2fc932b11725a0c8d694df29c2527485594d11d765b6402881272882600c81a942f086262bc80451ad8bf242ac4594d9584aa365492791aca01f403c80b88b6a01f5b7c10988b7089200f499588b904fa403cb6f905f042622dc224803d265622e413e812103f236e47dd84290866057c6d981a703465394894825b24ca40d48065129adbe22dc01e85f9265622e48948f3311723fd488f8f95076622cc9e3930b09f65f143cc4f339e66553475d84970926490c99a81bb307251f2aa6c85b0bf23cccaa69858a01f403cc2d953507361bc4377878d11765c348b891812bc61244aee924f1f126034214815f1d761a1481a96d31165405eb6f98ad2af544a645b9129202e616a995d32b0dd23b74b6f88b70bf255ecc4e97eb318257e2995cedd2dbe4cac45d81272d3e6362995c6e92656629cbbb955eb14f22cc76e98a711765b7c700808d042653aa76ed6f50dd23b74bef97dd234a22eabefd6bb2fbe5d9a700cd8530f563ce45b82d731e55a7eb4f88bcae0f1eccb835601a0be5802c01d8031179509ea1396bab15b62b445e548da91a22f2bc3d7871179634ec6988bc9b2b365445e53c7a78e22f2a5bd4b711795f76bee88bca6174c2c45e58a7b14e22f2c2dd85b11793b2676488bcaa6b54d445e5513aa2622f2a72d4e51179482690488bca6574cac45e4edd9dba22f28c1d18311793d7e32888bcb13b1cfc45e57fb8c9e22f2b63d6c72ff5625ec4b8a57313a3d7ac56c73f29194d1e0db9035268e62b2a46d76d116e1544a46849b1c023d1c87185ef27a65b9cb63885b318a438cb7393d3088209f4852948d093643f475d86852db222cc02880a127ba36d2c62ceb5213219b40dd86510c9e6314a49883b25521824a9a8f3b0c4e64dc3d185d70f924df445956e79c023d1c2f788b910b21ba4b738835108a3714336867d1d695236a468e011e8e438c2f793d3208e59bcc6394e90376193ca49971d0aa254d4b6788b91b8a19b433e8eb4ad9f5b3c13e9413326e5ee433a80991ffe511c10c8211092e124c99a817324a93d1e7a3873f0cea4f4c8718893208e194432796c7295622dc13e85ef10ae60a485281bb0c8e631cb678f8d11663cc4a49958f1f2a1a1c75a98a327f24f8c7d492df1d1e3a027a3cf4711713a3e7fa8e8f21d5438e87185ef21b61cfc7c6855f1c0248d479d912311921f249e387a2a247221442286772245438e9e990e30e7e22ccbbe88b90bde5b8cc00983110b652b43778f79242a36249278ebb276e1824b6c85d72d31438ebbe88b311720ecc5a893d30bde216c871905f21fa295c8e38b1523c6619cb0594d70de63e2c7fe88b9214a3f2c4598b2927c640247e793d310b6535c3798f8b1ffa17bc87188b9214a43f49f1900911663fd4aef88b30376411c24d80a12575577e05095df2c1a194432794929f9f3ea47e780f301f23cc407b962d2c6a5b6487a8ebb044e4a7cab398cf03764a447b1860d2ed259a2c67c5ef21c62f8c9e988b7319e4dcc5fc92d92b2222e486493b523b2417c81f8c49024a3e2c42294d70de63e4466090db2d9e61d42448483280a30ccc7f90d1266a102c6f6931b23c2334c7ab913718a2502476685d71dea3e0c40493171f253f3e2f7885b21c622dc45c93d320be3e2ca6b86f311663ea47e7971701f203dc16d96d91d76089ca0296cf03764a447b1860d2ed259a281fd3d3112a1ce481f98c72d9d4f4eb6f990f2ecd5ee66b697b8af0f0234bc34f478d0e3d1a984c8b70736084c98458d3916a192c3409098ae2f5c5c7d4537d916a4df4c6993d2a2e33de445e58c1916a63048b897e3116e0e44ad9905f117a3ae4ab99113318245c4bf188b7072256cc82f988d1d724e848048213007a1124ba480a303765d142489429222a126c8028f0f03de4994c1d9286a227444ca5184912bca22ecbc38ea4aae75f8cc60905f042622dcab9839122e256ccc46941711661a1498081272c225e3c8c481bb2b7e4fccad28083230a57a473e58c1a82e22cc2af88bd31825d248cf88bb2b7a14c4b7655bd917a3ae48cf88bb1c0256f43d59061282e22cc7d9855f2fc645dcc60837b018a030c10986852e9253849f98443024e61b42fc8ea3010e5934b6591591c6e39047f490b931ba3de49b08ead2a523a2c932958aa33f505c459855f2fc6084c046919ea2ef5f8c1099171117a3ae4a70930122ee5e6cbee953b223240d424d98a12fc145de45e941711665d2445d91770a62610cb765177917a3ae445d95bd0f56538409384432fc645c4980821320c2505c45986850abe5d248bb93f3200a63048698ea3010e456472090b9220a3a2c36d903524ca57c4a5885d71fda16647b65105917a3de4b868f89220a49c4ac550d3a82e22cc2af88bd29c245c475c98c12fc640148bb83a7117656f4c5381270886084c8698e071c1647d43709315299e53740dd803f2aea56fa869d7e31d7222f480294e122e245dc980941711665d24051906121a63a2c7878e0d3135434e45d95bd0f56049c22182130d0a40d493295f121a64f44ad295bf1fda1244c638e8d0bc64eec305860f1c7a5c34c6b92e50db64c1285cc6851c0e382c2fb84fb0dc24c54a6e8f3321725742bf0d171074e5f8cab997e1094e0c0489f91650426505c45986852e92028ca248f0f067e) (ReplayFast.packedGroup 4 0x52349a456f5adea3c746c296c5265622e409396c731b15bd6b7a96deb1b3636445d4f1dad763614b62812726926364c5688baa02b627480a8f1d243e5b7a6c2d32b11723614b5d8e4b2be6361472596bb20be084c45b803d0bf24cac45c88bb313a44ecc1898ad295a1bbc8b8970d249e1244c79812702ee42aca68916111663aec9db93bf01420ecc6d980872aca3a02725ce4b1b0b361436f93cf1b0a544c45d900f202a5b7c10980891ada35cc7a492b911663804a754d85916e3614c4e90151e3a487cb6f4d85a0be403c6c2905f27a6084c807808703f652d42488f2b2b49361645d808b1b0a5b7cb7a9733037612440fd96289b0b4cacaf988b8a01f403c80a8d8511764f4ca8988b720be084cb7a9733315a643c0dd84912bba6034acc92649b0b403cb7a900f202a4cac45c81bb1b0a5fec7af920929261f3c3e2983f240e5ccc8e88491218617e445b91832c024c2410b97671d6a3bec9ac500f98e65b7c8079513117630d4bb6803d006e2f84bee94e12c5a4f245648f150dbe47444218cc11f5e5b7c62485f915b64cac5fc88b916a2625cc6990ab29a23b2c8d4935d1166295c343867d2c160eccab480a12d2e56446e38cd31e425c2c70891df290656c46f892d11e3e36549cd8e812c4e048c96c98d926363d1499b576da01e)) (q (ReplayFast.packedGroup 3 0x638cc2d91190426600c2fc957b093662b4802987b024e63ccb08803d089e4264459974502ee02fca9293b71b664d1ac60cd85318260cac4ecd85313a3614b6f98413086524cc609832b13b22ecc4e94a32ff63d7cc60949330655b7e6c2932b11725a7cb6f838d060217e4c37885b29c222dcc608f39308e60cca56963b1d6222f2b1dd63b0dde45c4bc394a3091a3bda6c2cd85116e544c45d96c52a7e023410994ea9b0b3614b62932b11724054b7a81bb2ff63d7ca49879b240e5aecb7a81bb2d8a523496288baad775b7cb5d93d3284e5c1cb9994b71d92119c22495b3117658ec24888b32efe642aa46cd85202a) (ReplayFast.packedGroup 1 0x116a1544c4e97671b0a4cac45c969f074e630437886ef0dbe1e443c99171116e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000800020000000000400200080000004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000800020000000000400200080000004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000800020000000000400200080000004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x4000884080000000000800020000000000400200080000004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
