import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14f69728c)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x144e82286)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17d6f32a6)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2844f81f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15deb4566)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x110197) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e434839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 58 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x1b61742d81b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19626c45883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x156ea6290)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc35863) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x10f195) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14968b514)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1887092ac)) (leaf 0x1a232463889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e1e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14c8e8)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 61 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13be70280)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea35469895)) (.fork (leaf 0x19224444809) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x14f8ee)) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x152e9e28e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11b806))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x144858)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x15587a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437831) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x160eba572)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 54 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1776e75cc)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a6ad292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1a432825) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14c691520)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfe17c2b81f) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2b5)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x165ec4586)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(start h 2 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13ae6e280)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215c2a819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e635c69893)) (.fork (leaf 0x18628c41803) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x16bed029c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xce19431823) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c457891)) (.fork (leaf 0xc21742681d) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1548f8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb656a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1428d4)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1766e55c8)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1498e2)) (leaf 0x1822e45b839)) (.fork (leaf 0xda19431825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14b68f28a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18bf102ae)) (leaf 0x1b232462889)) (.fork (leaf 0xf61cc31853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1762744d88b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 56 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0xe21b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744681d) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689510)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1857032aa)) (leaf 0x10d1c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x161ebc576)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x17a6ed2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15ceb2294)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3746a89d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c2b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d693524)) (leaf 0x1ea2d459835)) (.fork (leaf 0x1021842f851) (leaf 0x7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625449883) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bd)) (leaf 0x1d633c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b635c69853)) (.fork (leaf 0x14624c41803) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b43582b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14fe9828c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe619c32863) (leaf 0x6704e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d439865) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x145683286)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e6f52a6)) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e27c4d897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15e6b5568)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13f6774ec)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x157ea8290)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd219431845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e2644b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1181ed)) (.fork (leaf 0x1171a5) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149e8c516)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x15787e)) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1646c1580)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1762744d893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x121812))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 40 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x141852)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21642b849) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x153ea028e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac33863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x147e88288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x184f022aa)) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61dc3a873) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1616bb574)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d284)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1528f4)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15b6af292)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14ce92522)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2781f) (leaf 0x5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63746d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2b9)) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744c821) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x167ec829a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f879) (leaf 0x122894))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 52 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13b66f280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xc21642b849) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x16ced229c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d81d) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1478de)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x146685286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1816fb2a8)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437869) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1606b9296)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b284)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15a2744688b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f89b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x159eac292)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432825) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14be9051e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1a224446889) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18ff1862e)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc29833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a432849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 41 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21842c855) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3544a855)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1508f0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x155ea4290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1942a835) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2a452825) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x148e8a512)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23646a899)) (.fork (leaf 0x11218f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15687c)) (leaf 0x1181c7)) (.fork (leaf 0xf61dc39863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1626bd578)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1101df)) (.fork (leaf 0x13e2744d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1a233c66851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 47 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1438d6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x153876)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15d6b3564)) (leaf 0x1f22e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1468dc)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x4f01e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13625c49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x139e6c280)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14e86c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744d895) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14f69752c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619c32863) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1101a1) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17def42a6)) (leaf 0x10e1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e26c4b88f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15e6b5294)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d89f)) (.fork (leaf 0x117197) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 45 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1576a7290)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432863) (leaf 0x19222424809))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c288)) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d857) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x188f0a2ac)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31833) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e899) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1646c1298)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2744d81b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c2344668c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13be704de)) (leaf 0x17e2c45788f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x16eed629e)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431823) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742681d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4780f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1558fa)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1616bb296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 54 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x141e7c4f6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3646b857)) (.fork (leaf 0x15a2744888d) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x152874)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15aeae292)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3446784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14ce9228a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2b7)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14d86a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f87d) (leaf 0x122814))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 41 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(start h 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13ae6e4da)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e636c698c3)) (.fork (leaf 0x10ea1b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x16c6d129c)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14785e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d439865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16629c51883) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84506)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x180efa2a8)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c16f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b866)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 59 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x140e7a284)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1596ab292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xca18c22825) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14be9028a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be3746d8cb)) (.fork (leaf 0x16224446889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18c7112ae)) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec39863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba35462895)) (.fork (leaf 0x13623445883) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x150870)) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1488e0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a815) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x185703604)) (leaf 0x1111c7)) (.fork (leaf 0xea1cc29833) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1626bd296)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744680d) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17aeee2a4)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15d6b3294)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba3544e85d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842e851) (leaf 0x87))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2bf)) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227448821) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21e434829) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a66d4d8)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x16b6cf29c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15069928c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431843) (leaf 0x6a054))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a2644a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683504)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x154878)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15eeb6294)) (leaf 0x1762cc5583b)) (.fork (leaf 0xde1a433847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 53 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x142854)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1518f2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x149862)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431825) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14585a)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1578fe)) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f89d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d83d) (leaf 0x121892))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1418d2)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1922a444809) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1546a128e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x148689288)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10315d) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x184f02602)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61d439853) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x161ebc296)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 60 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d4f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x112a23))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ae34c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x179eec2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14a8e4)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14d69328a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be17c2781f) (leaf 0x85))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bb)) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 57 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13b66f4dc)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14f86e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744a88d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15269d28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685508)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x181efc2a8)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x160eba296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c4748b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 46 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14167b4f4)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2744688b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x159eac556)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219422825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de37c688cf)) (.fork (leaf 0xee1cc33837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14c69128a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16228448889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2b3)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec39853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x165ec4298)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21c434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 41 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1726dd2a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1566a5290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b288)) (leaf 0x1762d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a859)) (.fork (leaf 0x11718f) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1568fc)) (leaf 0x19231c62889)) (.fork (leaf 0xf61dc39853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14c868)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1181df)) (.fork (leaf 0x17627c4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b45588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 55 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 47 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x144681286)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1538f6)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x15deb4294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10d197) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14ee9628c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x5602c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45288d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91a22dc5d903ae060c1354459890a160a22bcabf1592324a228ca4708a10e6e1cd839d047511561158a2508a3292c123444996c620c2223c30d047510f641b8d3f106110d608b81190489108e2d8809f041d1086672887e883b304c602857e882f16c42bb44138aee103e1cb83950475103610b8cd304250ff64e68c848457321c510822b14490fb61c6838b04750bee4f582fa87d727ac54b43e986aa0d6c12243dfa2da45f2166c2cd1f250f4e1668f9087a30b347c743c9859a3e32143c2871d590f1e1438eaa876b0a1c75443b3850e3a9a1d8c2871d490a961528e9e875f0a9474e43ad854a3a6a1d5c2a51d310e9e1528e9685530aa474143a585523a021d0c2a91cfd0e7e1548e7c871f0aa473d4365801639ca1b0c2b91c390d4e15c8e1a867f0ae470c433b8572385a196c2ab1bf50ac61588dea86570ac46f442b38566377215ec2b31bb50a9e6e682bd054e36fa193c2bd1b750c8e63d86ba864331dc34e4315980a1a6443f4311984a0c2e4a98b3685ff31f405082fd88da042217dcac715210be641b8d2310690bde37c8c5d11990bd63d7883485e70bac1a342f190761e644044091812208ea177c24d0d2227dc34242ed821a31f2174cfa91f560b9e4aa82ed19090b367c380011f110b1663e81090066043a160c08300f10aee5828b0704790ad662b8b78855f320c198805b06710ab66f98df5011f1a6c0478c86855339dc1288e78854b3a4c3dd8e94853f3abc758828d8fb231fa143cea104ae3a8a081ce631cc2332c71b41019c960404726400b801639747258e4d02d6002c15b82b91cba040c7068e1d1c5e002c15c82ab1cba040c72f8e431c8a38dc7158e1b0582382a0b5ce21198e388a081ce4d1c96380c65d8e0480170b1408182b91c3e0adc70882b51c020ac46f8816b051a0a7c15282a9050e002c8bd91791b01002e0058d8e850f0a1c6ce42a9855a369a152c2a91b690a7e1528dc4851b0a346ea416b855e378a081c2b9056e0aac15882b31c6638d47108e231c3a38347078e031c0a37f46f58ddd02060a9c14f8dbd1b7e36e46d6816b1b55040e6e68dc71b92040c15d42c585720adc1558e471c9238dc15f8e2f1c3a383c160cdfb1be632cc6fa42bf9c6e38846618e22857b0af46d482491b550af614f8dac85771d0c63e42b99c26095470a42b785560ad46ff42ab856e0ae415582a7053e373c6e88dc91b7a36fc6dc8dad02d236aa15cc2b31bbd0ade1588dec856b0ad415982af1bc10ad61588dee8567375c0018dd8856337941268de6855f0a341558dd2851b0a941468dc2854b0aa41528db285530ab41548da4855b0ab4157917922ee35fa157c00b1b190ab61438d9a85570a341538dc0851b0a941468db0854b0aa41528da285530aa4155917722ea35f2155c00b1b150aa61438d98854f0a3414f8dae851b0a941468da0854b0a94153917522e635ea153c00b1b110a961438d96853f0a346cf829f054a45c48b78d76854b002c6c2429f850e364a146c28d053e45cc8b88d78853f002c6c3428d9b2a0a1e63c8d90801731d46c140098012345c00542818012345400542658012344c0054263801234440054261801234240054007801233ac0054005800a328c0034257800a32840034255800a327c0034003800a327400340018002326c001425180023264001424d8002325c001424980023254001424798f631dc647424598f231d4646423d98ee31ec645423b98ea31e4644423792e2001a119c96f000d08b64b58006845725a4003420d92ce001a103c965000d07fe4b1800683e7258400341f192be001a0f7c929000507a6491800283cf247c00141df923a000a0eec9190005076e3e68006837f1f2c00341b98f92001a0dac7c5000d06ce3e1800683631efc00341af8f7a001a0d6c78d000506ae3c4800283531b5400341a78d9a001a0d2c6cb000d068e363800683431b1400341918cf6000a0c6c677000506263398006830f19c400341818cde001a0bac66d000d05ce334800682e31994003416f8cc6001a0b6c661000d05ae30d800282d318640014167800e185c0024165800e18540024163800e184c0024161800e183c0024159800e183400241478006182400041438006181c000414180061814000413f8006180c000413d80061804000413b800617fc00041398bda002209bc5c3001104d62e08008826716fc004413188fe0022093c2ff0009048617e800481d30be400240e785ee0012071c2f50009037e179800481730bc400240b785de001205ac2c1000102ce15c800881630ac400440af82e60012056c171000902ae0b78004815305b400240a782d60012051c169000902460a08000811304fc000407f827a000203bc139000101d609b800080e702e40024071816e0012036c0b5000901ae059800480d302c40024067815e0012032c0ad0009018e055800480c302a4002405f814e001202ec06d0009016e034800480ab019c002404780ca0012019c061000900c602f8004805f00cc000402d80620002015c02f000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc257810718fe320c5c98c8318fe11bc32888fd0dbe135c3e981b5155a1742083cb93190611bc272808f18fe13542328d03155a13c42b08c87020e058c3cc879d0a66063416c85ed036e167419083bb03ee1a7c1e782050c161afc191410799062ab408385d0881731fc01380250816155447484d109b91556012802300aa04142578039190600dc01d8aad09c5152e46c88e909a21372272caad0abd041e23781a10bca041c2f644d78342069c3b044d199be09b2257cc7d0526044a205cc7f0072320c01b803b09a10bde14885048417414420590528413437c8708b5b16ba091a101c11318f9041663f803919062e4c25780250072155463f803b0006009c1248203004a008c02a8105021a00a402d84e5069e12bc01b803919062ab42aa8c7f0076000c12488d90fa617ac47e84d509ae06d40d38247029e0bdc10581bd0b2a07dc104837f0af9082e64389391341080e2f6820b040609b447484d509ae053c2c881f68a03236428042f785ce092400882f710ea152c231855889cb00940138039190631fc01b803b095e2e4c272458786fe15ea29bc37f0af913c62b08c7f19061a5434784f1127214dc123823d10761f4440345378ac2320c34a8586821b31f465b810c89cb139405285ed196e31f43288acf052e14da2c3c68f09e224e411e8791048d135e6418aad0d26135a272cc83155a31fc46c87d3036a161a257c025006e00e46418105155a31fc02a803b004e008c25785c509c9179e3eb8b7e8bbb408c81c44e5996e082c63e84e504d9098684c8261213512868a184a08b8b00dc01d80391906134463f45c38b2215ea2e0cc7d053204322dfcd010afd166e245857883cf253c0f38b3c8ae306e40d78b3c8ad7069c240455f8dc22a646b58502820b00e4641859b08de16d4082454d8bce17d459e45498abe453a250c55f229911be56c846f1909041663f803919062e4c08244818dc21c821f3c7d10f6a12021edcc211832324a082c59b004e009408288fd121e17b2082cc7f07b61f5c2cd80a5020a170c2e2803b049217042ee8c8509aa20142a684610dc22a645bf819109a50f96242857087b7170c2cd8105014a31fc01d8027004a17bc2ee83db0fae06d21edc003007600e401b859b014a04142e185c50bba0f6c2f38247034e1b8439043db8b3602940828025004e1794011802900b60f6c1f285be87b700ec01b859b014a04142e185dd0be609240018025004e00e42f28c850b8a008c014805b0a9215ac1ed81a70dc21c821edc2470bea0f9c1f283db069a14fc59e84a1038a15da2f7c8fd121e1412269c1ef09a515ae2b585ef11fa17e22f7c0a5020a171463f8c830bba13540da87910f321e743e985ed036e080c0fb859d190e1a3c11e8931134115ae05281050b8a31fc2f28c850bde0f94230834d0b7e14fc370856b0bee172c2fa8247034e178a299c5330b8217e648785ec8bc7178c3ad45f798fe17cc487880f103a137440245f38a6e17742f945f5990608b4119899e8be731fc408881f1009135e34684d68ad723643e988fd0ad60bdc505854a8bdf02942e28c7f0bce091c0d386930d2a321c2f585ed121e177426a814f036e080c2ce81f68bdb09bc66d826a8bd7236436f87208bcf320c0f881f3133d179629985c1121e06dc13545c58e161c4c2e285e39a3e1d722eec7090e221d6a2e8cc8308ba268a2e6c5cb166e2d5c6108c92836b31fc40281b5100506e60dc8c7e8b972ce46b98b3c8b8b1c2c389875a835f06bc63f45c38b3600e464185b50b3631fc01c8c83006e00ec01380250b55170656c86510a6d16fe6428535069916f62c7857a8b6b176c2ef854e837306fc0dc88008b572ab428e850109c5166e65c8c7c8b2f16542c4c1bd0af9161e37687211346069c22e45758b2a15f22b8c5af099d15ae3768c5d152d15a65dd8b7c8acf437c27590e08acb06f42c14561990626822afd14704ca45222acca0b125a24aa2aac037011e028463e8c7f0072320c01d8027004a2ab428e850109c515463dc8b368a93028463e8039190615242ed85df0a9d14de29b8c7c835f06bc0d888008a9f2ab43708ad31529153663e8819102a14da265cb930fae132a299cc7d0ca214ca2a5c87510e608f22a4c0a118fa00dc0478c7f0072320c01d8027004a2ab4268850109c5151662b8a948a6f1d5469787568a6731f447e86df0ea914a6438886f0479147646c86df0e3d142e373871e8a132be4188450583a209aa276c7d7170912be55684ed11b212ba281c6e1159e2a52280c8e9038a09b227dc82d1a8620ba278c4b1190513b613782ed09cb23a4271c71f1a5e1c7226ec8e908f113660d4824689af31fc64184d50f261e6411e8247125a268226acc7f1006350c40044d3835608f2267c1bd099d134646c84ae88ab115464344cf8b2215fa266ca0d10e21b9c34244cb9776318c5be44c9941608f2263cb930fae2eec5be44c5990a0d3c67a834a8987318c5be434f869e321225ac2650b8912ce14c8274896324c44d044af955a1bb438f44ad98fe18e45c9880289470c24181823a892f12e426080ad09ce0912223c313088d120612888650f261e3a23fc84d10a2114223ec27d038a09c223dc2510f261f743c74479836e09d223bc27519c609ba23ac409080a0912233c9cb1aaa273a231cb01160608f222ec9db13aa)) (q (ReplayFast.packedGroup 6 0x354068823a809f31f4150804f0211195676f88431dc1123e247823a8bab00242ea85f0821f043c63e42f590760bd20d8c43d036220fc123464794ba2994649464380ba0912320cbb516f118263048dca867f0cfc72a45ff8bfe44ea31ec5ff227118d619f8e56855b0ab46fb45f98bf2381a315cba7170118a605082a1041d189e4d18c8283fb07e466781fc8a5f15042978c908c4b443c5db91108c430534310462386520fa4192814d096e188605781fa8c3f3ffc1ae90008c3b3cbc4518f308c374144526905281cf320c19880e70665186618d8a928c2f001412246159eda0a5c7b546139e7a3cfc7978f311e46339c78d46119ffe2774800460f94be324a19ac335190514fe29f8bc5190918366418339194a0cd22e5c45d0b96091a305c0d70bb609da203c2d50b3a12e2201ca49148a324a1b2c21b04290d4e3ee87e304790d360ec81d704750cb63dc882c857f0d3464242b98fe21fcc11e42b78916147c25c42ab84921892154c7ed0fce08f2152c9f713e608f2089cc7d05da32e40894287880e100c64841019ffe0da480040ff952a3594548400b8c16183414382a505623a441548353065a002c15582b7057239cc7308e751c420afc07f8e231cc61c0c6fa40ff9bf6383c0808e231c42398c7308e031c0a03fc3958c7c820338747058e1b1c62390c0808e58865b0cb47158365020638fa1a9c36502060d4c7218e5b001639d2306c29f1d75182e75e8ecc874b0a7c75c42b1874a182c19f8e5b05620d4c722460b9ce20cfc72a8e4b1c9a39bc7318ccd1cc10cfe1588e411c7e0afc159c2a71c4d0ac6153832d1c590a9e19f860b0c1a0ac41598609054d18361568df88c1717e470446098c1231f46e486531b8d18266e380591b91181e7bc80071ef518167db80051f71180e3018c7d211a11cc8454603a11611bc8464601a20606bc88245ffa26a164c89945fda2ba0a048af4361a2ca00248b34353865a38c41b085f9056e3832196c3530bfa0ab419645fd8bf2382a2fdc08b154e321a2fcce03014a38122fbce611cc61dec3ba82468beb021403c45f38c5a1c7a2f7c25504891796319880a8ba31ebc41945cb927226a2277d0df09de43822e2cb8f16fd0de636e862d0c490dde1bb89dd19050dbe41881b10312091a0d2cc7d034a06a43ab41b1905a06c4418422986f20dbc1224225842a083c04c82450452089464845bd899616d604c82448b674144829820b14ce321a2d5c05f00c607da2b8cb7b1a8e2e0a2b5c3f501be0fea2b2caf115e608f22afc80518fd156e02883468ab31d9412342af99060ce415784c10972048405682448aab146c2908c908a9b10d4122803f01f9152e0e681830bc20a4c135454582be083a299c1bb00f1139e27384e90489149e06380c90475140624f849d047504d60028137026a0c020d1cc7d0eb2068c3aa44e587d20cca26eca21190d13562c7848b0b05132e1078213014e132610f824488172e4c5cb82d506610d2e5318a69048d081657f8b78837307dc65781fa835f149c5ca8c828357156c2ab826a80b70dfc2de405980b2195c64240398b621592014c77d0efe324a012ca0d0991008e014802300b600e46418c7f004a06ac2ec8b930fae132c2da8c8506962ef426141ab804a00e402d8029004631f463f85d90fae320c5c984cb190a130c5de846d0695041e5058a92820b44f42dd913e80771b9c5068a92806f20d468f8832804f16741dc402598fe00e4641803700aa016c01d8003004e00a40118025049204140838111040a2e4c28081ab18fe102c3eb81b4835732141a784c506962f1c17381ab035e06e42b88b3915fe16440e284e48357320c5568c7f0a0216ac26e8b9309aa091c2fa81ab037a14cc6418aad125a2682299c23d0d1e321c2ca8533168216cc1bf857c8a672bfc2d8857e89cb15fc2d944dd8ec61b8439044d795fa2bec11e440b99062ab420543cf86963212102c0250046041c01480391906009c01d8c7f00b6152c1028c85069e13141a58bc705ce0f3c3d785cb172606e21e7c039190631fc5c98029020e016c0118205069e13141738c8506962f1c01b803b004a015408281110072320c556802718fe152c00183cf048e13940138055004a008c01b803b020a00a40018039020e04441028c8500b613141a58c7f0a96320c556834f05ce2f1c1e782470bea14ac57c8b4109ae1f5c402883d09ba311427644f59dca3be2278cf2f04463cc2272c5f518fe1f5c57c880517022d0441e8841188a137660c8c211906324c4f189a289af21044f28bd0879f15ac2714205806e00ec012802300aa041408381110072320c556802718fe152c5c9840b0fae06d20c8c7670ed20f6a088c11118f9041e0828c7f0072320c01b80550076000c0138023004a09240838b930a0206443eb81b48323320c63f8b930a021354556819118fe14046418b9309ae12ba0c8cc85095e11bc2d585ef08c211b43708205048e0f946418c7f17261b841e781ab047a064454c41ab8f6a06ac5da854c879f0f3c54c44d799062ab4205cc830dc2268c390876308b90f3e64181df13410c8e27a8c9086431d9c4268916820f041401c8c8300aa008c0128107190a12bc2378461155a1b842a242058342069c3ad418da236098c88e4107804a009c63f854b020a00e402a803b004609242058c7f1906) (q (ReplayFast.packedGroup 6 0x24e468e866a8f37194463e479798fa0a640844795a092417a03dc07b0cc91e3e0be826a8a0b0a4c282478d97122e44649478b86a62dea3c4d0c30f0f435c87547858c060f442a48609064e12841d74783977200223c0c89f048d1dbe44f86768edb0a4c63e476197261f5c5da8b7c8ebf1f443ea823c8c6f3c3479143fd990a19245dd83fc831318dc31381890abd1d765c98b7c8eb707143acc5950af11d5e29585168eab2adc31c874f8d32238438f47498fae31fa13dc27b051209c23a1c8d90e8508461088cd104251d1e46a87438fa6233239fc6a90ec61d8239dc62f05551c5e10e81550e2d1cde23280c308651cd6148827686df17a433481f306dd0f6e21e8841107a0f6a318c63105551cce3f5873197762de219bc33319de0cda397c6950ec61c8a395c8d50e4f1f8446645cb8b96320a247caeb091d1c5e10a8cbd042d1c563f08b8f1709123e49b86ac891b12342474713990e165404283b88e230b2c161470f82b6199a385c08d07711c2606b846508651c1e249858f0b051a7604f80810d391c0e3818aa9089e321a381caaf19050b5e16b893f19051bd682f90610416411481390308de340b482346dba05a410236cd00520351b5e7ec8fee87573f647fa432b86560eaa303cf351e91181679a8f4e8c030e9c78f45ff9e123c7a2fecf091e490c861908ef88bf33b0c76c44739d863b4a1efc3c70c0e3d2a1e3c3b10c0a3cda1d8c3a70c023c821d3c3a70bfa3c2a1d3c3210bf23bea190c29f07623b9a14fc29f074e3b52160c24d00260fb4160429f871e0a7c762400791be001c1904079849a031c04181cf00f10a9e15383c6857b0a9c72882bd08e639a21c7c2a7071e0f7c729418d831a17fa30ac18d0c29180e30186148dab436c87846d3a1ba43ba368d0db21dd1b3e85a90c68d9b41dc1e446cba09a4192364d04f20c51b1e82690628d8b408c81d46c39ff64042360cffd20211afe7fe90128d7b0ba47f242cd9eaa0b3235dcf5705991ae67968f408d6f3cac7a046b59e5a3d0a358cf011e29002e0058ef0878f39441c742a7878e0a9c71443c79c4a38f21b0d15306c10ebe8a88360874b454c8ac4327a2a24562062c0c51db5002e062800b1db90ac61938ec6818b1ac41d283c7075e03141588e8e8d630c9c765463d864e3b221b0d15506c115268a285488bff44c42ff4615a25e17fa304d12b0c790636880818c8c0743fc0c643d1a1f60f421e4d08907910ed684383b484c3421413086032125098613090a085d33e9417443b39f460eca1d6cf9f07590eae7cd83aa859b3da4166439f9ece0e7a19dcf6306750cae7af832a8c0f3ccc302cf1d0c033c1c2fecef70bf33b8c1d8ced1074f0a7c760438f9cce0af214fc473053e0ec41d38e891cca0e3a14fc29f1d6511ce72783df9c4a38e2156cdb905590f4e6db82ac86c30f4c1b085fd22c50d861b0916a87a70f7c1e985fd22c10f4e1b09168831b063488c8601221906360c6912487a30f4488b860122150f460c6912287930f2430190968793098485243b5876a180c84a43b584c2428a174c3b507920ba47da43c98c0a3f0a1dacfc71fa10ece1d983b505d23eca1dac6051f810ece7e38fce875b0eb41d982e91f610ece3028fbe875b3f1c7e643ab87560eb41748fae875b18147de43ab9f8e3f2a166c2cd075618547bb43ab8c0e3e121cfc3d3073e18547ba439f8c0e3e0a19dc3d1067618547b9433b8c0e3e02195c3c9065618547b8432b8c0e3dfa193c327076a031474683ac864f0a7c75b42bd857a0ecc1d5839f1d150af614f8eb4855b0cec2fc82ad06560af4193860888df11bc2398c7c882716b42094533849a026c299460fa0a2414c2d9860e8d5b00044a7892a8ba320ec2e846a7849a020403c45e598fe20fc2f246a3849a02f404d80788d430dfc2c7805b19c616021bcc24906f11a7e126809f00f11a761268532828b09440bb815d0289133612684cc8d372e245d38b7e85e30bc463f43998732105a23cc27d08f117d6067824d013a0e040e185f48d170ffc65c83f88d0f1c8469387268d0b2a4c69a8a9a8d0709b466a82708d0315fc683857a8cff1604671857a821b043408843e796060f9a05dc255017519f64058c7e87730ee4643467b800224aa33cc00512e517a64e38c8485030a042f4467784aa1b6233aca27190d19ce5118c86858700041614671944a321a337c0030ce919b64d48c828cd7269c641446788ce3212334c9cb1909199e1288144876f0edc64343bb8776321a1dec3bd190d0f061e08c86877f0efc6434665849a01e2198c331190500d61248034865f0cbc6414301800a0c022a9c2630aa501be001806e8cc709443c743498692321219cc33919050cde19b8c8286670ccc6414661900631fa32fc9a1190519761408c688c7f2694641435186a232121a3c347190900260048c6e8217042c63e4109821231f231ac24d0d0917c63aa8c7c87431d5c63e433f8eb231f2159c0090be101060208c830c7e31fa062c3a1018a39ac0818e611cc639b43b58c7d1c9a394471d82b31c420364711416b9c421bf471140c58c6a0cfc7268e4b02d60cfc7258635018a0acc71e8e25067617e4156832b057a18241938db7194e36e20b5ce371c7605ac15940c59c420314711465b836e196614982768caf2a9c3768a9281ab0c6418f823a81a3) (ReplayFast.packedGroup 6 0x7e249ac01f00320a4c26549338e46346439247c7907e1f1a497c7e111b2249446643b78aae17ec55383b70812321a1dbc703154e2ab464383b705aa320a492c86b10d208f2092ce631cc204944138c7c9243249c5498aa712491bbe5678a9086e7019c49041f786e6155c2b6801f0032341c49385df099207dc2fd8a9286e7155c2b685ab1a0e249c2ef86ef0aae15b42d58d07124e177c036806903ea092c12086e106e51bbe0fd81f700ce1bbc370824106e7043c23788f286cf3ffc1b3900086c740047ff836306e624b6642861119050dde7ff8cfd20010d9e1bb8367190924ae1ee903c924f27e4493492981fe249e1bf8c86924b0dfc643492380ae042a490c06d03ed247e2bc8d050afd24766428acf0cd31944334491b8e021bfc26b45f198fa2b3c2f847f18fe22bf45bc4919959e245e5538a9c922b23b4548491398fa0a4c087430b97660c2a46ec6e70d1a216446e4911976a0aa45bc490f86fe321c4fc8656921707d403481fa90473c8c79c478998fe18e441146e587a21b943c44907a1d60f42480cacf18f92256377889491f72a8c64148f3953634cc54847e58fca321a264c21d099123be2ca858291db27fc501823c91bb280c35986348f5b0e2c16383030f590c4e0c2800d062600f446e48eb807a0cc2073c0ef01e2039c21a48e786fe16c426a48e584e633041354711990a0afc67983ce8bc7178c63e437d85c60df438845a5852608842d280a1042520664fa881891bb08ec29380348fab193c3ea862d0555236e55686390e41234e4fa88d1954e2a4a467c7d506f1232e2dc85449183033c45e4323a1be4384277832289cb320c28f84e4917f147c64148bd813a199205fc0bd017e08ea450c4f7048a2d6c45048bb8dca430a45cc2cf048903ee07d80f903e922de67683bc91671a5412348b1821232fc08548af87f633cc1fc48ad990e0f0465883ba91572d0469f8b3a915302841fd453f879e0d3c29f82e7166d000e00184150489229e1f4833889cb320c18384e49147052c0fa48a18006091a44fcc8305aa0aba44dc9510cf5225e02b8c7c912b2ab45494893829612e2448cbb50fbd223e5c98b8486232f0c188488d804a2fd2176c2ed00c20422445c757058a15ac12248879fd23214804900b0c223f5436b475798fa045c04b810e8a3314643ab488388da02841fa45598ec61562440caad152902ae0fa80ab03f121ee328833e9057046c08e8c908e8f23f43a3459b8b1e166a203c51f080d1f2e2c887ca8f3b321c3ce83b69023321c046882b0b3a1e7667f83b88f0b16541dc46cd959e1be4548441f8e0611bc20f8a9a8d7b095c12346258c4a1e1231ec8110d990986408826087a70f4c31e432b8f220caa1d6c79107590ece3c883b28c031e4435e42b187a60ac2062c3d301890ab61e982ad0c010ec61e982ad07610f7e1e982ad07bd0f1e15683d3078e3d22190c3d3055a0c8214fc3d3055a0a7a1c7c3d3055a0e3a081c3d3055a040a1d3c3d3055a0e9c79246b180161ac2301c6250c050636312818c8c2b189430a43d18c4a0f42367c79d0d9d0ed640883b48793204483c83c88dd31e7485846e58f3a42ca16cc6e50dd208f216bc2d705b2321a43cc29308f121de46b884c85a7091427382d3097521d60bb817b047521ce12284e705a212ea438c6dd0fda1cea431c183030a08ea429c4f11e79214645d88b9048d213e63e846d021e0bb404e80510475213647e87eb11991e8e4a787a28fcb2a9c3f24837990600f419b482f990a19445e185e89057321c046859d076d20a613e86828b1316c42c448279cc61dac73042a7990e40a410582a6904b05f4148827290472384330482185260304138481f855a0f4c14f865509e9207655386eb15250cce199881b86ae0d64648481995462a4a40bc61f1fe63f4c7ee480f8a921824250880e902b16440e281b88f172e4c3c54813819609f42ed8682901711bc567834680170f4c75e880b00151e768538aff21510f4e742814f1d0d0ab663f82ad0c760f4a3c8c7910f3a321a408d07d089e41ea407d15b06c1202e15880c490131bcc3578634900f14d428b480598ae1a12401c17d02fe2dea400cc2715f22fd23fec23d05521a2e37b864b05550b8617084050d15081e1038b3e8ff310fc21940cd819a032c54947f78de61bdc11e478398a61e0a23dc23d09ae1edc23d47f5977617a23f3cc8705ae1f9634c84dc808b008c02280348fbf2e4c27647db82fa1f6614c85ec8f9f0b2c3d647cd990a2eec32885e8841b189c106865e8f5b0b94161444f8f5a2af42278c828f5b2aec6434175830e05d438e409390761ebc417407b812601ea103c207166d16862d085858b0a160a2e5c83b0f5a0be222ecc8308ba172a1afc35f04891f2e2d785828f93020c351478f85221e3a3e3c83b048d166687590ed0ace432c86943a1925e19ea0d0c1a703420e8215ec5250b320a02153d031208a416a081c2a702060af23e2d0090f873f747f9431591c20c523e0d0510836414a0dfc7af167e06fc41a47bfa17e434a3decc7d014204223d8cb9318fd1eae7828f0c8f5316442c147a5823231f21a5d0510696414a3d1c9310cf51e8618e8317047507360e681cf04751e7e0e081c304751e767ca82d91f2d1e467ca82d71f2d19ae3c8866282e31ee45da832d02e220d22e5c2470b96)))) (q (q (ReplayFast.packedGroup 6 0x18ec19848eb889a23aa504cb930bcd281e23a83ba940b1fac3204a0385260d9c13849ff85aa0ada4fec7d716fd27c6303832a89cb320c122803f09c927b616a89ec8c7718ec63f4079813e0e0403c49ed8b1e1302455c23b0a4e103c34f452b8a560a1a3eac2d506710f0e37587d4846707cc11988aa846f11d41bf83c283ff07fc11b88aa9023113440845558aaa145a4d6c23d11da19ea1c7c0d918fa392c413829e842f132410b416b871e03667108e2302d6036463e422d9e1e3c8c4d641f183e208b445545378b6214da450c5b106fe22824f4caa313cf0a943424935814224d24f2c6e91fed165e2d8837f0b2a15ec687859693c7027c1fa49e18916175c1c887a893bf342c2be49dd90ba217c11e49db89161ae2118c3e90462206a1c7c38f0206209c72649d9967a355c59f404780aa017419a4031808e00c419a4811990e0b54408495b886e256a4b3c81d12cd1af620a8a630d7908a67ff82292001273605089cc93af0cec79c8f4c8c6b3ffc31a900093ab2eec62b898918fd0b861bf82e093a323ec85f49cf8fee1bba4e6c3f519fe0fda170c47505c20fec04b824487671ee45a1406b877201ac1e0433b87660cea195c3b306550e7e1d9839e8d770ecc35d42cd87660b324e5cc2712e913766438c0509b924663708918877f321c1228475059e0efa4e4c6e1155a2a7235ec6bd048920c63f588fd1061271e63e80c1023e043a4e2c70318ae140a4e1c45f025204524e0c29104d526fe6428acf06dd265e6ba8aad0076265c549478f8bb21e3a4dec40f0af526ee63e80a112250e0e1c189f9190d26e655b86390e3d1e5e63e80570f2d26de0a381410ca226024dac1cb072e027435349b3829a13a425f49b18c3640f23d5cf3d0c2618743d549af8b2216b41c881c50b0520962ce81f48f4f19243d3478f904a33043c749ad89e23ce22c6c58d0501111686f90e116ba1112080cfff200204041af445797ee2ff422b49ab8c9220fc41848b39166321a053c2930426029c10749a9856e147c4d249a7843a07ea4d2c0ad098122ce45984549347192c19649358526083a257cc7d012a0a4c257806d80da084a110c0951269086e110821b1921268604a82029327315c4c9499f95462012177c86705dd2676642835119560afa4cdcb8717562e12432c86510ce08f24cccc850a86015c1a349978dd60aea4cacc571031200642d880093271bdc4ae472f976a13f45c047258e4a34643974991814211941fa47718ee21ddc10443b39eb61bec7ac40c5876603144c78ed6818b0314776498f9dbe3b8466c8ece8eb3405c80a838313f2321a222d0df089643820c0c181048d10e6219844508723242160c3ed0eb102fe05f82c0931b321402b8469068d262e49c893b128202ea4c4cb831a8a2de24c3c5e102fa09da268c34d0ada199a137c4d104dd234615288d0930b0dfc49388d1190d260e616800893030aa4416497f8ca20cb239ac1b70e691c9e62c88f90dbe1c9a4bec6df119925ee82d905d0c3640f436d4979977613b2136c27d0a4e09b24bbc97108de340c62b88f28ca72ed43e387d710710166329805918f925d63dc8bb5166d25ce04681f492e30e0c4fa8c8686f304fc1bc41a983521c724adc44119210cb6481832c834f069c4ad47258d2a1d8c392496f81ae1f6a4aeca0115962a421bcc35306f1243e64383bf196a0f02474c26d198a09ca35cc591123d1ad635c86b51e5e3cc47938f1b19cd233e2ec85010aed22862b6858f0cfd1e4644a826a834f1c840d3871e8d9f09f40e2827687930744410414582960512199cc830aaa0cca1d6c3c90d9d0cee19d83ac87670314777426184c2415c83842e987661e441748fe690ef0ecc7f146e987663f82130c2610dd10ed683a83b49097036c4ae48498416321c1a5884b1092183a371c0d90dc631f237ec0d90dfa31f237dc8e918fd14fe06c86fb18f91316262853e8f5b04fc09d8910891b2ed457c87de86fb035411d848d06f91c2e36f8876870b1184237846d12da31f218bc317070a1f3a359c391121d1a96643859d0e150b0600682c088f7051c23d449989321eb2344c64b119d18d64ef822913c21af2225c4f911410e4e42c86890d4a18d20e7c1cf01b60e4c34f42bd88960af219bc3371905123e4f9848e8b27177c2c98bd70af917e61e985f8899b1a3c35984cc92db2a9c3708a9692d731f40888cc50215248e63e8299124525a65c9820c92cf00ec15d45238a4a148c64849658dda23dc436874292c741cc1da496195fe2be42bc495f80a600d21f5c0d701b20faa32fcc83172618e432f495d81ba08ea4adc20d048d21c6325887092b3176c2be47a7907e20ca206c29308191976607865c82e3252c0b882468cd71e9c3354957838a09f40fc463d88f608f22b6c491092608ea2abc469086511ee0a0813d10ae11ea1f5caa707d50d9e06780d30475090631e86ce83ef0edc69a8c7d08de320c0fb85570ada177c0a58c7f0bb2131c642824100a2103a1b1cfd51fb909661b183671921090612c824b04820bb212cc9391282042c12c811092ab0dfc8134945954e321a4a1caa7152d080e63e810f1956080a4a0c05f00c607e238acae717661c5249fd05b11f71ba483782608c330c1c47d8618876f341c2ef83b7124e2a4a49ecc7d00ae170249dc06b00e607e249cc06700da) (ReplayFast.packedGroup 6 0x206a393c16302b222ca268c0170026134205fc013002a02fa36ec8d90e4d1aee09d8a9689131b7439d4145891207040a243138022003c18942e98d760ba2166c2cd05d1180635d86008a930b3430043a58a920e92193c549064d1b1651a86c4936b28d481b49af946a40d2062c0c514750e7e7a9839e91d73bac51b4787837a1e1a455c1cd11551e0e48287828b4727d42d148979766297233dcaeb0cf51f4637e8a4c8e5f23ac64146a3837a2782348c485135d19ae5638c8508de2b2c44b83ce86f304ec1bc460993ee1a4205ec0bd1369121e3e8866a865706bc3974317890e0c5a153c609054d0ab6156832a810302043514171986205c240fc81f21c11b6636b86d920652c3e2c88578923331844db4533810a14ca3dbc7b712312c3654590ea95b7318417d43c7878e0caa545ca8b21bd08b66308b78842b06f40f28214801330ac004410d9e721812023cadb045900c656c8031008e04321b5c36b09912c2e0e882930c152c262c8856d0af129462d88a50960b1b9c375823c85b732141f4824505b60d3a57bc58f123d06fe56388f282e306fc0b84af58ada1602525ca4b0ce9181e27a85fc855b0ab4278860695e7315c54dcaa315352bc6325882c823f047c0894a41954e1b845204aed810215b2574cafb16f128be20e8a2f14352b96618895115f625d2514cc8512a628a251fd00b147d296e2ed8a5a919b1fac4664adb95b63ce23e6cc85159e1f323d9c9030f652b8e731812b1cc1259e4b389d495c311b43144a9782822a5a097c12d025d2b7e6198c2715bb0e444ef42a1854231f256dc61d1e352b4e569832a95b3437c87082090bdf13e427b85ee916322c463e4ad783a2176c4ef4a5b88c20c1452d4ad39502181a25ec4bd1a1612da562cfd5190632147f5861f11fd221e4a7882e82e705cc38f4377947e0ddc44349af8bb626ba561cff315712b062788f38936f2a8c54947b38f6626da20cc485143910468289053082210646484abf835e283a55ec25704891af67a8839e8837106c35e4abb9dd228da4f1cb7d1ade2de2314c3970c51161e2ca858690130e5c4f146918d22202255cd009147d0a8615082fe956b021c1f44ab38dfa2652558c1bd0b62170a19dcf3906750dae1b5821a955f07240e5823a9557018c03988ae95432a8c3424a978dce2342546c09f0d4d202642c880890f3030443c430186aa0c02314c09d07e90cee7f98f4d06763f720adc15b0c512a2e53290e0950b13d47874a8385ce2cda540c4f50bfd16d623a85b494ff11842328c8512fe31f253ed05120a61f0435e47878b621e1a35eca690d7929ee8048a3f206129e664282dd06aa0d3a30ac8bb224e18522dac3ff07f60b742da4a779e9a0cea539c24507d20c02538c4f51e1e3c8a537c059065a31f2536c0a1014d185686b90eb07a21852097c12f192108962d882248b872bfc57c85c294d70b8c16147c58f8a28fa3c3c56d0f510f7e1ef832a820b1b4445d878702091e0e616878294cb13dc27c82448fb3035c3ec497b8ada1ae2304d033208a25ec304905a94c3318437c8acf14ad297657c8c590fc2223a400cc051001296e1c88443019610ca458c0a11161296602c81128b1b103c3d44285850a114c2c6465b818209f432d48938b22224a52bcaa3153929566078c091925294e30f8fd291ff1b5c36c4171986205c44ba485790ae216411e400991fe0022528c7170b79199e0a58666928f315c46947658526035c13546878c661d9434343a1928e0e8239bc39108861cda436c68f06a51c9e436872690df21bc331c7b30cc520ee63f8639172606d20d8c2f5048e19140d844178722105a33ecc7f10761e6433e49d98f5e2d744ec48cd98c223dc466498587222612527cc7f107e18cc2af467996b619e2526c6ed0dc2141463e4a49959e2a620b9c1730e451f167f58c8519063f5430f87c4948f2a9c38f4a458c9e0aaa20ac21b042908063e0824520a210548294003a0a2414c3e08003069507ee333820103f519ee49b894f0cf529065658a9c923330c418545a398ae24622c2c5a30b0900d6011803482df05bc38e481f96a62d64649462f8dd618bc38f473b8c9a1cea3acc9eb158e2a62304c20b204d128630484a08c4b2a9c4f586e115962a620e3c9eb159625b206cc1c701b2207a082c1050c491b663ac86d88d8b1d6436245dd8eb21772156c0d9038e0ab21d8c0d9038e0ec21efc0d9038e0f7a1e3c0d9038e0f1a190c0d9038e0c8214fc0d9053d040e06c810289eb071c27a43a7838e03641d346b1838e1ac2005c1c700163c0478b4549820a1522250c105094128fe3ac901e9477071c77f4a37838e3bf251ac7592041010e4a98b40806b010c01a45818b0233842bc43fd82ea0ff2518c64b130128b63d78b4b13b11e0644e878094572a9c63086ed152528a656a87cc82a7054c3334a2798c21bb4466480f873615e230ac1050c2a203a1b7c65103460dba512cacf1529190657c86408c0b181419d482582962092235c8f910aa1caa159c46b0565288e0d189be94433fa41bb8fea8c273ca43094a1f8b5a30cc4ba4a1d838a1ae250dcc8713d62a9c33841c79de6071c77a48539e363c9c4294a19872216c44ef4a118bae0e1c2cd49df93be15da507c4c1199e12f24e8d05b13a127862d889e0941b22ec86b4a0b8916016e2d8805a8663)) (q (ReplayFast.packedGroup 6 0x33bc2b045e398fa1b8456585e28663320c18383308edb0164328876d021113562ec84d49483031475e82b08abf157c64241fb99be07ea061c30501851f2e4f58a408f5706f43e5432180221eaa023c321008d06260c48c7e8f13051c3c4481989162bfc5da8a08823b047463f41cb839620624fecbbb13f9147646c8c7e893714746424285860e0a1221cc6df08710546007815082bb126c0ae4b3996723212525ca4b190d044642a811080132f04004472782ca1c9a2dfc5bf0aed27ee1cb81d9018e01ea3d1c9fb0f4502060dd8080937b26f463f46698cd232125aac08b0c6129862dc83f6886306bc4e8442b854a2982048c0b5005e0242163c2c7190d08fe5aa842b0862164401c41fb847e094c0fd4b5581b603742b64b5385a20aba5a8c3e906a332141a78cad06a12d3e64382d5004d2d3637d88d904e11e2663f835317261e22352cc8705aa1a92163c2c707711e263c98788969731f4234805705d918fe68d863e839b0a4c0e6826a969321d423b497995f225e25a3c6f9168b2b3c07f4b3b9766246c11649d193a22df2587caff09162ecc5bf48c18106230255acc850a86015c5558998822f317408b43bf990e113401f83be8fab320c28f87d494ef0e4456b497998ae25ce5d9898887eb005c008840f0b620fd2387c1b702ee052c38748a988de119454a40df98fa035c23283910526264445480a1058a037c05382448ae32e342b848b99576195463f48a584fa16540e289728cfb07142ca80aa88bf177c62b857880e32b9c038411d91c219f2087cc7d023a117c08747df976a2be43ef4497848a0b4424b4047808e29da26cc2bb172625e21bac2c9056d087610e88a486db05cc26c4231843a087c118836d06ea09122fdc703190e11d431883c10bf622e2107c463047a0094356411793ea195a034c069041d025e63e8117012d02fe04e80be80d701ac1574237859e08da441c5b111052aae67b83488987177c26189d19ae22dea4b5c2c7094629aa038cbb516fd0186038806107f5257e11d84a30f5522de57f8bb513111eae43a895e8c63321c45b83ba841f321c03988b70c61019e78688531e521eaa032c7bb0f72083a02fc05f12d601c403383ba80bf017c03283ba93731a645538722934b321456389530bd118c60398069077517c611e87f70c610c6e63e89030dc219442f8404782d60f4c76b8abb1e1e0e9c023831a915b2e3c5bd479798fa11a406b87969133000c4e843c79e360f1a40fc81f21bd123662c848c903300341f68665810a199239dc65518fd18161c1837b0d0916de23a88ac89eb309c3548898863f09f40db8820863705ac1e98ed7157611cc27a873b1e0a0ec427886048153122c0548319063e0c1c641831b18c21bb440c861913f214542db42df83020b7c1a448bf8b5e15ea3a1cab70c721c722b0c14d09d212ea2afc7170a3a2cea28cc68f137112f659a8560887323f43a1435f8c72157a145c9f913ea2cc20c0c36906bd02a614588d90dda05f43f08aa7091614f42ec8517035e147c0c040a38152028c25e429b934a12e2145c28b02f231f2145c5d909160a2c50e848b0a7a27d445f428b872207142eb827d091605f406589870a320a2c14d84610b4210e205cc3cf01720d1a4c5c14d156922fe0be8517133e22fa4bec6f908d514761aa851c91b7177436345c7837a084228dc68f12650a1628d83590c1908d62e382848187110c1cd80c2845f0d541ad8235045d147616e83508313062464141b5811e14720c0cc83137218e446d8695036a157c10681808b6f2abc58742b38b6e0aca2b0c4c913160912279cab70c721582268c8d912f912d60be85e10a2d05460a4815109a10756555824483332b3c07f419383aa064c0cc8422847313cc25a4235847208d412248a582aa086238acc610e291a9e0e586a6800f2294003498b810e262a598c1bd0b6215ea411c5a905651486786882314ed0a162908284937b17e432a8aba839316c44de41798bb20304598415d82f207240ae8666934331f408b89a0966b087459a4b3d98fa11b44584b3b8b7a2ce6026835b0e212cd60a681b8966711842194b3182fa0a6436747a396021e8a1cfcf39073d2cbe57f8b78857327cc4fb8c610572081258dc16b16352ca680686c4964b27c430e836a964712142d6857a963f18447ea4b1d8206140c7264b1b8bf22aea39bc30f0e6d2b0e6428feb0c3e2b0a46bc2970bd9044647b87eb02211e6e3cf826c874b1e6c2f84361874a0d82088c8d7144d025e04b8110963316c42078582962f2a9c3e88758962b2a9c42348a9872222a256acc8512a62b544174b1385ce254c4c848a988ca22a21dad05b07692c461bf875a9447212c17b4557990a31f447e8acf1445030e061855695e323f45784aeb90ee3fda45ec40f1179292e34a8a4a9583398c0148e60920316541bf8038915316c445448478dc229221d7c6fd06ce240454c43a9838a15d20adc5b103a6056a1d1c3a307520fea103c7b9040d010e6128042864f0c9c1d748098b6220222bac37f0ae92116422884719252a5e02c883294bb040c2394a4da01a26ba51ac391146928ee3128e4c946f165404681f886cb0a241b24a358b5a15da4f0c12705ba0fda459c04b00dd1cee7828f0d0bfa2b021b8d04b20bd0dae78283b113e213c2118c21b06e20daa117c231045e) (q (ReplayFast.packedGroup 6 0xf1e015823a832b118421b855f0a62065420a43b187620f1a3dacaad0dda242a3d3cbc30f4d072e00981ca82df1ed4188416d82da05ba194c3e906520a6a449c1bd16691cbe6418c8705aa0e1c035462b8926224a1e3cb25078d185e64182d50e5d17de5c4862a8373049457186170bed02be05781b8898313ac260401d80420072150cc7d00ae0a821fbc2dd01d20fda445cc7d01420a4c536888a8f5306f43d4441795fe2be420b41fd93ea0e62043c01f003209f42648087036e07f24d0cc7d01820a4c4d0475b87da1d6a2dbcc8706fe16da1bbcac306ee2ae2473c5d911cd2516493837f128a2a724acc6fd0dda09aa36bc39112b1198e11e87930cc5151e55c8a3f14421b5a151c2a30a8d1a96643844d0d492b9e2c88b228b8b2b9c2e24027990e02140134b4798ae200252fc30702fa2d1a4d5c4950bb207144774775935634f43d34533819e14ca31ace631cc204943ba863494a7414452f905291df0dfc47747df98ae1f7a4b4cc83156e25a2200cfeb190a1afc3618a530dd1007600e82dd08012eb616882449693164459847538ea21d4c41645458b5e1512441c0c10526074444180a10b6211b416e80a700c609144ccc11900960452179cc8508c20bca0cec2b1137a05ac71b819d18fe23644098ba892df17844b747ed990a11a44cc468b8fda1a2a39fc9030e7d289664282e3144906764de816b1c6e040c72580bd033a0ac45d78abb1dae3b3c4de816b1c6e040c72586fb1692236463f4b4981820a645a44a2586320d1a0cec19d05ce0b8c3e6419d98fe0ac45d78abb1dae3b3c4de816b1c6e1c3438d81031c961bec46c8bad0fae03040e284b31052067c0ce85df144a32142368349068e33dc4e88b9319052ebe32a8c7e8e7f1944567873e846f007411b454d82d638dc226808d0206392c060867d0a992eb62ec89bd02d638dc0818e4b0562236406087db17512eae63f8ba99d9e19545d24b5591c223647828f45148f019c35e49c18dda291a4d6cc8508c2157a4c8c875138115ee2be8d0f0af500ee556803a918311d45aa824490471ce42f545b58b6216d22a3c5471045018e04c8063042516d61bf85b48e2725444d646c1990e0e3438945798af22bfc2458b64869b0dfc11d834d11811afe35f86c114423fda170c5ad05c121ee43d8c7c92ff3214567894f0bd124765e1897e87eb11b405082e307e911ce0b58472922f0e444c841f3990a1f345dd81f312390ffe4f58916816f02dc07483fe957b04945718abd0bed2e9e6308b94910f221c6424ba59dae2aea1fcc0b707f1129625290de8a372a9c373851a9747040c3708e4c861b318426b8b9485870c34161451d990a007c010851c974327e41c8868496a3008400e8b5096270e445894a0595f228125cfcc2513de2fd2240c55909010a26144829519212e760db827d04e12e6e46188c5152125a6641863912d128d65dd8b7c921b16b424286a080e731fc6418b9300e509a618382688eb32a9c3ac48f59776278a456cf271e7922562d6837f0cfd0d7e5c9835e87f7159445641a78dc622546b48880831323d44868c9280e7320c5568639107606240d3406380c601cc1fd4631990e0dfc2ca86308a3b118428e43df9e0a13c41ef472998c22a522dfcaa70d321ca21c1ca350b7e16b46438577154e0e0c54c4b998b6224d21d9cbb5076525b61c1837f12da321a5a8c475059e0c02477c5ad11dd16fe2d685be945b195463f4999990a0b944cc4a278fc2289a49dcc61154e242a497ca37190d249649288cc9247250449c8922817723e44974069990e24ec045806901750b1e643808d0b2a0b1a485ca951ad22a4a329cbb5145913463d78652894f437c22284a71215097e63f825f09a2232424588b6934f05344d3453f976608b228ecc85060a2d42268c25f09a231f406980cf0ad91346630853f0a3a213205ac7e109a100b605a802d04752e5e64384750c612e563f58b8d976a2de22abcc850ca2155a5c5cafb131112c655b84b0970f0624123480797262e123eac92901fe166c64343a58b1e1162134c51f100d097e1d28c8704d2097c557443199060b5419c87d508611fce0d7851f170112263f98488955f163c1bf8aae968f147c29e8516955f16c42c14721866a18ec3068720874b09a429f825f074a037406d875f87221e1a1d2cc610d72234a0a9cc61168d05260a48152867f029405081a398fa23f437c83a4830f068c19f8187048d198e3af866294d7052c00b8aaf0b22242a408c811190d10061bf847508011d562b6823b081e1d0e1648a6a88b316b422c46978b7630944ef44f389e6320a322c75511c21a646978742887b191441f843c8cef1a5c33b4321819200f41904b858fc231844e84b7796ee0d4c4e84b7795f62e0a5bac51f176a1012409c1c510252dce2e988228bcf1f5c5da8b7e85030a0c1404405835e179c63f43f9880a0fe24e4cacf13912dc614988b0940f02ac503467d811a19f22eac049022512d618784b488e311c42ea4b6f990a11b417589988e6731843994b6d976a0bd25b5c87505ed2da60d7851f13a1010e5d9804296cf2be45b2cbb316f12d8e13e879f04e91fe61bd87f896c30c7c66b887880e31f5c0384b5f8916176450e4b5b8ee2207a528c1bd14a119b60748127096d18fe641863f0cd92d66022823a81b3036463f4b579366) (ReplayFast.packedGroup 6 0x4c4059813710c6111c2aa4147854e123c15385af052607440a18c8501421254032894f17862c045a182d7126e16440a3448f9356321a1d2cc830f460e94643420f82860a9c58085d9184e071410781c5190a0a9c2ec87a3074a321a107cc830f7232145e1894f1686077c16b84950b22051c33d88ef190d051e5ba84c08287321409f8143028e083a153c48f15c2122c153448f990a04fc0a18147041d0a9e6428af1000232144a78b01178615440e885d90f520a9c5ba82d703a20a4c05085b111ce084c643848f0b22078425c4af199061e8c4738c868f5317642d88c5d0d661ea22a8cc270aa12b866428bc318fa19444bf457793f227d42bb49838e0610ec54c492d98a62ec44c1427584ea335c13842a79406060c4744229a07a0a9a080c101045224b2561cb2914421b124e6c16b17523afa2dcc2eb0b7211b44e648f59d9e23d255dca4d118228865108ff2953b0afc67c834894d70c8411d4a4798fa028416246658bb21992520cc7d00a20bfa171cc8306aa0b8a332c8e7190e1a8c3f686ed128d17ee5cb81b58bf606d21c0c09f070219921a0c83706820c4a51fc4b10479289e2d88a7691cf0744473498f8bb2122c28b48eb9552110c40247ed837a276a2eacc85002e00543d087ec864731f408c85d48473206c117823882472a2c09183228f6f2bfc24287b682d705ac55d88eb131e11ca503c0d7053209aa36cc6d92089272630389d709e126f675e8102936b2ed429e8b80935f2c9c5958834905b321406a8b6e8fd3015c41645458b5a0bac57041d383a615122f9c7e915e10b6616c88d90be5161e2d68586851f0bac236828e8c8f191c3e3455b901a214a147cc8501aa156c11d4227851e089c04a8212931b11cc540497d881e2b9a17ec05705f925b66418639155a189a4b5c2d1060112fe25f8cef0975259678d84f11e460e7a497c5910515155e63e86f90aad040e0818abb11d6263c52e48f58a9a3b5c4758ba91d7e2972358cc7f1d7a195458d42cf8d620b3a166c5fd101a1ad442982cc9183403c4d748ada01e26d2362d00f0d8921de80689b48d7f21dc35f488390ee3fe2374c6e90d7d21865208f1090af2904789400b9482002a062c0c51e2120360628f128bfb031400540d981b217f22ffc0d90bfd17e606c8f0e82d705ac2fc43d382d60f4a081c1030bf11eae5038c868baf058c2eb47899182321a194c3250651198e42b86628eab00544b547518b622c4a3a1c4a30ea90ebe42583ae8e7f31744b2416f960605ba39bc6e10e7d1cd64fa8b46881b028420644b18962320a38dc3030e850e961bf83a488e30e444b6429d853a11c238ccb7118f90c861848320880b147c20246b7890a1eaa326c2dd16a1182e0078a6a828305043c44285850a320a0a8c17702a1155e2ab8c7c8baf1f1c3cc880c8abf175c39b4025804a2722214cc57155a009434242cf8d6a0b3a166c6bd05990b3e52382cc843f1f5c5c98c5716f50676236888a8103020463f41118fd623d2040ca410101030e78d84f10d6d0206061800b043e030c78280811e0a0b3c2a481111e89020654e85490c023d140cf8f13010231640ce4081810210a40818ebd1379087e78886b50a9218047a28067043e02040cf86dd1c9a040c75e89bc843f3d140cf8c610222157c0818b1d1c961c6c10f455f9d7a26f22a6c10307a510a66308e4d02a61be456789290d49020621481031c9602045d48ebd056106760ce81031c9a218421c419d9d7a26f2040c0c1036e09f42ed8b0b033a05ec1cd808116110b3e78280c3147e153463082ce8a9b15342af860b063e176c2ef8ebd137a040c5d18b1d1c9a2b0c3818aa7159e251416388748c172ea475e82b08a9b392c0818ebd137911ae326837888533af44de42cf8c3a25f4726810307a6031400586b50d6e3c4478d81111e09067e78d84f1115906760bb87348187067c75e82b1018a1534642819f1d7a0ac4062846b04fa0b3c642819f1d7a0ac4062800b08d610a47828f110d6a180403389bd020639340ce80c51e0a3c44033827d190a071414980c3043e31fa167cf1b153a0a4c0db84f10c023cf47938f111e263c144de81031746393406182ce8a9b392c08189bd147e3c4c300806710a6044478242cf98c21c2c42e892111062b2c48589150e321a2a10fcc61038a040c72688f9174609f45138869059e1d4410f892e8187176c30580c302ee2eaa167c1031c9a09f43a88921190e1134046854d0b2a0b3c1dc44298222067a171c2d10c19067e75e82b1018a32142358f450a9228fc4de81031c96157c6428b2518fe2ea40cf81770206392c18f8c85166a10a44c6808105c608ea59acc631746040c725805702ee3934561823b166a03fc54a88f3190e1c0c493808d169d2cd6171880a964b040c725831f060a0c0c5d18c6318fe2ea443a8ac38102249c5498aa70bea321a54ecf1b001613c435b475181fe23443a88378947f002c78986b49173217c186486b90d60c322afc0c1052611e2235c30908d6157c23583d3018a002c184800d1e8a0c847678ed711723c4c35a860100ce214c0888f048abf15241e980c50016003435a8f1318fe0c845d4446b820639345d18309001a31fc75e82b1018a11ac062800b0612003435a8f1306422ea2235c5490c023d14630832117523c4c033885308d63c1220ac4d716f1))))) (q (q (q (ReplayFast.packedGroup 6 0xa44146809d10720a3402781d10522177c472817b0e6a1bda41cc5c511ca176c37246f78b62074414881d7081e277a36cc04f051a027430481d10f1e1bdc2ef85db0db2321423cc32108f2031c40b874288f30c840e8829108f1205e2b6870e88f311e40bb840f151a1d0a37bc04f051a1cd40e885b1052223940eb817b081e277a0f5cc4903d51b962ef81790fc627a236dc64b0ff620e2130d031208a0ed43fa82610db623fc4f8873b15011b6631481990dee135a1dccafb0fed01c65c78070851b0a3436c849309220ee46418818851b0a344088c82851b013c36c84910926122c6428bb315fe2e4c40b8b83051a177c0e2826c8db3013c64381d10f1e16c43508aaf15f2177c5da89888cf711b405089988cbb2424568892c896703042594615a1e60f42308cfd50b8e18522e2c17d02fe274222fc58f0922117a261c6e111010d8e37b8a9085ef135c4c4411f85ee2dac0bd838b0cf502760278c7d01820a6463f809d19062e4c08f85df0bb22744146827d08ed047e0278c7d01820a6423e409d98fa047c02780c105321a2404e8321055609f423b42ab82ee1d0a0ebc17703ae23920f5caa511c619720bccb930985047e642804f06c617642ef8c7d18fe047c5da815b131225e457f887903d605ec207411f809e31f414c80c1023e09f423b411f98fa0a6406083630bb6177c0bc8c7f02fe02f443a800111c21aec31e86eb18fa18b415585bf00b2047a1b1c04f18fa0a64060847c869b2bac7ee87711fe6090455c86d1079a1b92191c6d9127d0b2e43a88e485372ca4561861106c505e663e8179009e31f414c80c1053609f423b429b990e31f414c80c10646163c63f817f02ee05ec1a68491059616dc5da85c5053606bc4e88c6308f91fd685b8882831b42dc0c646158f8a18522ccc58f113d0ee61908c8707da0ee20c6c7f50b320f44250818d06c11f3e2508445120d1856818861486330c643e748b1888e01aa30ac6cb208a09043d4861482073af408146158da2258c30a4883a17e220a082c6c70f2a090408248ad8c0643ac45683268dcb180c4b186e5064d22b61e884a08dcb1b942504883a16e1fd42cc83d109420c9c0c6c18d0da71b543698567219521ee85f87f490933fa464286c3163e1ba2130d05b04c11b4e45d86d28feb22ec86c47a9a0964182365d0490d951ad682490608bfb17f435a4603a24e180a250d1270941131e2ef84c6832b110418281948e271c4c11e45d7801a22f20b3c1670bad01a64a0893900d114e656787a8856714e415942d985b231f21d5c3ab190d14763fa8c8484d3120c13443a78bf20e9a1c0c51d190906ee0dd838081b317e406c4321801a0c8224ac4950f6917e60b585f886bf0d7c63f481797662dfa3b9c5dd0d910e961d28c848e172b1c4a689d289732d6c3b984b88aab0124318404f809e199225ac6ed0fc201ca17ec09d05f9030e28f84b48017002c06144f58f0213d20f5cb3103d61552344c2fd18f9013e027825f18fe3184150870b10be1a24186477b86421d0a1e6d03d07991bd6237846101fd0f3637a83cd20911dc681e86cb0d8e412410590270b8d125e5da8206879b21dc51088ac845b16cc52983cc840b398c3bd8e60809f205c6428c7f009e318443d404f98fe321440b849718c231f406080a118fe1f846428bb3102e07442d88a77040a08b459d8771190e03fc237804f0e1e103c2e1449798c21f840e885b11092176c59d87710a6a125c643487b8fc207442d88a7702a61dc464348498d66277a422c4d702b6092420745698fd615a240fce631cc22b8c3bd8a7c879b2114424404998fa11d402483cc892f1a64553813d11a1088e2c88223092d1ed67f48c8515d61ed204cc099081222ba28ec2dd0a39205e62c8af917291fc63d08b5886ef3f7c7f983768fd316445ab42238b2226ca00dcf3104463cba00cc019003604023daca4d163e171a114c22911f504164b1912702091ea6642846f1556202a189c0790626233a2a3c5472061099613280288f4731843da44259e3610920d9c95317662d040d9830a8f0b231c4648b788b9f173c30e839e8ef32bec4ee477197662d9c102805a8eab0dfc00b84910ea9173e54289648567173c159463f85ae0b5431f472f957222b233dc58f15e90ee65358083990e113404183b8892b2bac24a45c79fba171a314cbb31311050e2458c830a3e0c3c0a14425950a10922e3c8831575165e237846511e50f56187843b0e110f361e683d50211155605085b10b8d14d65d987f08a43111c28b43c1990e0b542c783c089bf3214175846d1569136e0de85968773321c16a858f0771135612f8f44814f074405342d991fa21ea09ec13d027e0b62260cf1b09e22b4a25cc77104121de440f4495949a205c460448f89e21482212cf23012b13c44eb406d98fa0254036440d98fa119445843ab811a1e121d2cbb313490a3e6428535051d0a9e237842515210a7612f893c841f31fc4b48b8683bf01643f4406d80da080a0a3c37f09a9037e2ed8a0680c7074463e80df0526119403141439906321c2c7843b0e5d04de7ef83aa8263103c22c40b3990a2f0c0598c7d0ca225fa059c2a70bb232140e883a5041e0a4c0e882a70b5e050c0ef84950bb23214000814717be309449a840d0142232c26f84db06ce245c14e88f308de2b3c4898a610c52) (ReplayFast.packedGroup 6 0x31f42c88483037a0fd40e9409b93ea35d435d881d0575010e02183af190e189419186a280872be463f87df032631fc1918c7d190e0ebc612826119062ed402187b90aa22cfc4a8809b128e0c1c149846901ae152c320839b02e210ca021c32304c2320c1838bb50a3e064c63f83af18fa309464389ef18ae010c0f0409b990e133424587d718fa0a4c55381c50b2227bc37e86eb0fa214a411e886f090e053c15b84bf06ea0b5c4318a4b0136112c1b9820283270c8c332416f8dce118a021cbb518ae31f414981b7077205bc2848043158e0f0c050846901ae1d943dd81930e260b1410b851305ae13dc5074171984a1ee418884a7060e1f5c5da89cb040e2cfc17381710fae147c2868513068e267402c83251066283c2f787c682e317b414b817103be09542c884c5068e141c19444a7860e012c1ad84c4878b1b9c28c43af990e2a9c4fa8c57075e201419186a2875f0c8c1308c87036e2a9c63e82930d46164424583f500720e5c4318959152508ce4a582330cf10c8e1e281bd0b2214dc1d78c7d078a06f41918c87143218921d7c3c5037a16441d78537190d0ebe1918261078a06f42c884a70c4a162435c839509260d9c1d744a7878a06f450c435f8fae237c41e835e88f314bc2a943eb852e077a096cecf0259074e63e82930142074c1b38a4116310f1663f87d715f22ed415a41e1852606f42c885b1070a0284536822100ca084c1f48b37167e0b9c51c834f07d6012c13885bd14ca07841e243778412129c37d868686473c1471b82a91e1a3b3c191859118fe195423c83771e8a272475e847288f331fc32a8f051c6e0aa47868ecf1e3613c4791810d15023af423943778dda31841bb8984864711e420c84790b220c8c1bf8588899f2a9c37089030e4a06c21bbc6ed18c223640e288cd12c21572191cbb5219611e41918feb207a43cc7828e3705523c341e980c500ce17f48138c7f0fae0ddc23c8591072216221bbd067099e158c17484010bba0ddc3e288191439133e8138feb21e625942d882e90802133c2ee8aff06ee2dfc5c987c48ac71af40e28b551e8a1ae43768c6115fe23342aec7ad10d511e663f87d718ae2be45da8b78878b19b44b54377a16e321c813849520621b2c82282410f52258c3fa8a0d127e1b5482890530f82180c53487cf064d0c8e1918591038a0f141bb83b0878b0c8c50e8493092216441308c7d06ce0eba1d8c5890a6e249c58a8c86875f31f414985891482103a1bbc59107221622191caf913a90c6e4f581be85ef0a6c63f4261990a09842ed85df08f2176435d8c7f05372eec1e182f684c318d41308b5f00e231fa130c261190618d450e881918fd0986642847904c218d414d89eb158e2a9c3128a9918fa1bf42c88c850b1202841ee876d07490a6e31a81c51431098671b83d31e0a031415486d91e8a0b3c03386bd109218d423c8c851e1a3b3c50e841916be2bfc2488493219643cc5e1826106ee419c18d836718fe3af432a869f07fe27f44c48473139239345c88c53053620647ea429ba07a42dc7f48c851c6e279414d8fdd0ee23fcc1208563079a258c3fa8a0d0daa180c19384a107a243ac86f90e109722b645ae8e6300320d2c1d8832286371ee46428bc318fa0c6c328890312fe1abc4c043778c6a071450c4261990a1b6431a8b5f21e628742498491207a164485b8e3707a63c1406282a91e8a0b3c03386bd1092071423c8fe91e1a3b3c78d84f10b6228642c485371e46419c4fc840f204e275c5538847075e17743da8c7d0a0a31fc75e86cb01420a4c53682210056195440c84730482040408483771faa157413083c520a11b6631a8c850db216c40de859113b615ec2ef86b28db31ccc63086b315fe2d2235ac39f09e104b663f8ebd0caa2632091c12d02450d960db83648d3f19243dc87a70d3e1fbc46b469f97861ee427d40939786024a320c5e1030a03742f64635990a18d4320466398ae2a9c4fa89668c8325e463f4635990a11e42d185d9036e31f4351829308f22a9c4fa8c57152625640c281830a261644207803886ef393463e8e370f2a1ad4822903106ee207c1d84223824a2b8c11144f389e6320a2b1cfe90ac632122c5c6e31992234a2b1c377157218d41d844f3972613ca1eac37b0bc20f522aecfe91e0a0ddc51684c089d30d9c2f644e197762bbc62b84d9971e13b21b7cc8506de31f223cc47916be136464384790b3a071429b44d998fe321c2ef81c5116e016a23ccc8508f225e463f4389990e0e24013447991ce321a1ffc7b91786194448184fa8773280462b81be85df0f0c62b803b09b10aa61e989cc851b0f0c331428190ae214a0ebc2a90c81064e37383fe82af1fdc4ae41558ac61574341404f809e31fa07aca0d21e622b2075c15709d2138204ec58b0501013e02781d10f1e0a44146809d02aa0274146804f03a21e3c07585df0bb603d423c8c8482ab320c5c9815503a20a442ef8c5711ca05ec37b41558b8a23942ed815483171bcc17741558dca1f740bc40f597662b3c4c480ff15fa0ee2075c04f0db207443c78291051a027447281d702f6103c075804f0522074447285b102f6075c2078c5713bd03ae2e28b93035e1bdc4fa897911d632143a180c713f6064c34f84230d0603ac07a815503160fa4197806f17591b6636c8c83172611ec02781d10f1e)) (q (ReplayFast.packedGroup 6 0x7840844091805a010c63e8091049605c20f0c12d07e60f8c2b6867e82e331f414c8c8500ae04242e985c90b2204b40b881e104f211da125c1c50b22321402b80cf01a6092c2b6818d05b608e40444091990a00b4021822901210aae642802d0452010c2ef809085530244642429b819e205c1b34091838a31f414c812d02e225ec06985ec811307142c880cf01a60d9c43a856d0112199a016cc83155a08a40e2804318fa0a642c88c8500ae31fc31c802d05da042c49186e3019e034c125814b0df615b411d82c10e3e01cc000886d190d00b663f804318fa0a640488229190a010c2ef802d008608a463f8c83172625b42ef81c50b223214154836905360d42154c04318fa08a463f8c83172625b42ef8299190a0aa40a88a1d025a0982154cc850302091416e8350834f17643ed409199062e4c0d385c50bda17640bc402d98fa0a6450e812d0122124c01685ec85370fbc1f0857c84c3124443a84e8847332141f4824501c60d42119ca790e2e0912114c22918ae2be463f8bb5131108a6021817d008608a428f8c850a7a0c1c4c7422998fe1f7c6414223990a11b453c8788821716ac1b9810a83c30fcc0f040898296022425f4207955a041c01d878a817319ac05c864283c332141f883d906a208e41f4418d829a188425f417182f60aaa096cc7d0532033c17e4125976a2a0c1a8409b8916297a021c1250466026c24280430bbe338c2ed85d90b0e321c35d82f6824b010c11985df013607142c881250bb61b844908b22824b0494119809b038a12142c885870b5a2c8c643868113f228aa092ce4d18fa09840f08c830c3e3f5471b83d31e0a0aec06282a900ce18047f586c318fe19547678ebd08e63c3430386b513ca2ca402182330bbe026c2ec81c521e616442428b57216e3d142ed89c920ce3f743e28125207a1dc41e685b90482258c813818d206242fc8228229127e2b140b88200824b026c1198591090a22fc13081e11906187c7f58fd51e0a38dc1e980c50552019c63f86551d9e3af42398f0d0c0e1ad44f28f4513921f1443b80430bb6419c7268c7d057618043618b2916ae177c85b8125013608cc242805a824b321c813861b20621b241b8824112c60bac1e5818d217e24fc3788ac506d60494571822309ce33bc539409b808608cc2ef8ce30bb6176404d8c7f053622dc35d8c8700b5048e7ea90b70649026e04d882703c23f5471b83d31e0a0aec06282a900ce18041308c830c3e3fac36180430466176487985db20ce17242e98ce32196177c7868ecf216e31fc75e865508e6181c35a89e51652048c27885b1025a048c81e826103c2320c30f8fd51c6e0f4c78282bb018a0aa403386011fd61b0c63f86551d9e3af42398f0d0c0e1ad44f28b29008608cc2ec87d70bb6026c3708bb521e6419c67190cb0bbe42dc481843d16da0c4455384cf06961c94363820904821b44301836109420f448758a0d12c61e54526887712aa1f1455889c9040e3d1444484388623321c02d8b2e825b3c6c096810d1fba1f143b883cd0482258c506818d0daa42fc301822906c22b1425084c107be0f447a284d51c9643ac12e80a1044213bc54582130436012c4e1412398fe010c11985d90fae176c04d8bb519c6177c0e38c8700b62cba04dc1e11faa38dc1e98f050576031415480670c020984641861f1fd61b0c02182330bb243cc2ed906719c6177c7868ecf216e31fc75e865508e6181c35a89e516520c8c04d832918fa098404d846d207a0c8c0f08c830c3e3f5471b83d31e0a0aec06282a900ce18047f586c318fe19547678ebd08e63c3430386b513ca2ca402182330bb21f5c5da90f30bb6419c67185df216e1ee41498311204e29343658241024627247a284d511ee077c3de43299e3613c4188812d204e0434192c7710482048e81e8feb1faa279486590b71fba1f1430883cd2062437c8708963208a2d7427c88990319026e191861b04c20784641861f1faa38dc1e98f050576031415480670c023fac3618c7f0caa3b3c75e84731e1a181c35a89e51652010c11985d921e6176c83385c90ba6338c86585df216e026c7a289c90f8a21dc364824102460c4481341239c9a31f485b903106e2258c506818d0daa42fc301893f06c21bc42508ac507a20dac8758e631cc22b8c091432384c2010c1198ce3190e0c4663e829300b617d42b682e781a62902119caf918fe08cc5da8c5713110b160d785e718fd0aee06285fc856f320c28f830705a20d5419c42338bb2010a0ffc6ed136d07c64388429160e087a0f0cc7f008605e42ec804283a742dc24a8fdd0f2a3fcc4b1818d141a42fc36a893f0c0641141b0903109422ae41e88019161905e63eb81788087010c4738322832707fc0f8823282e32b8c1b5416f8dd605ba098c1c51421010e191804316bd026e376893a8087321c19182610086026c0988c8313ea1a444cf4131838a16441348183030a04c204dcc8713ea010c63f832304c205c40c981d303c2026a10bc3450686042204dcc830c7230a43eb8c5717260d7c04d8af3103a12c44cd852908ae2fd20f0c6910085074e1308323008607142c88269030606140984193837a1adc1ca85910906074a0b8cc7d13ea16442a281710e7e1a440e28459072a218c13488e919061bec1e28c830c72315c1778b93103a0a3c1288a3e82e3) (q (ReplayFast.packedGroup 6 0x2794594806101b216c412f8c8506fe1d5404c805b0376124c04d856d12be014c022863b04662704509838481b3409c091810d0bfe392c02b846d07ea02840ad81150ed617ac499863b011e175c4af40618dbe234a003c035004638dc1e98f05018a3af40b580671e1a31fc00d8c850216187c016882721963fac02190b71e8a02442ed81c5059e1af48799067038e1b0c370903d00fa3f544f28b2909e20a442d88127000e049c00d8035005a008c2ed81c70b62010c1488c850216187c7f58e3707a63c140628ebd02d63d1416786c300ce1af463f80910dc201f47ea89e516522a9c392903d20ce43cc0e28f0d219642dc16a837f0416026455886c7088a1cec12086d10c060d8425083d121d628344b1879510ee1f144e4838f08da02842fa821d0746026c16288a6800f409c52681230d96275c1208f2301b23c6c725805708da0fd405080b9043a04543b5851b000e0edc03040078cba1b84553872521e642dc22286d10c060d842508bb512060f445bb90eb17222e2450689630f2a183c0038002824f006c01a802d0046176c37088d2806b042c6428c870eaa0dfc01a82d5004631fc2c8802d0086071412f824f04ce06ec4d3809b024e08ec4af80450c7606d43d5412789261c3a04dc309102e128a01ad029190a042c30f8feb1c6e0f4c78280c51d7a05ac7a282cf0d86177401185db20ce010c04890f300ce1af40168c8705aa31fc00d8591104e432c85b837f0416022c2788035190e0dfc0218c8502162ac40488c7f176a1f5c15a40359662124c04d82910b623214643875506fe07142c88057014217d405c821d10ea128c11d80350445026e72580d913ae049c24a903d0d92090404d81791fa9049e71b88271c9603644eb8feb07a603140b582cf0d86177483380670d7a42dc0958fd513ca293436482410f8a40c41b88963141a1b54301836109420f4487584450ec61aac2f141258b22160429984910249008e01686e10046006c2c88589130902d647c80b510d22a9c37080ff13ce18b4411837880fb2e4c4db86bb13a227cc1a9402380fa010c63f802d02161b7414881d1004632141828391070204bc2d882a314a214c411f8b33086e11040ca821b008a084404f875e804700b403e86df0036234c642810b005a31fc021807d0dba321c14881d10e2e16c41bf8aaf0e0e321c1bf87550b22097c0dd895f0ada18ec01185fa824b02e45b5407d80860a440e28c8502162be42c885b1054605c4182812708c200e424884931446212c43a86831666073c04f81e3032a01f410e8219184e0fa43dd812482e300b4370801b11a6010c085801b190a02440e28c7f190e2abc45b412f990a0c142d889ac8037318400d8c57144d006e642810b0c3e3fac71b83d31e0a03147a28ebd02d60b3c36180670d7a31fc021809121e607140978c570bbe16440168827219642dc8338625143a12440b890270bba006c2ef8c57143a31fc40c401b9faa074c00d80d91c96162405c839716d5074e3708aa70e4a0dda00dc34d0036275a0b8c5df18ae07142c8853682ab07142ef85910b02117c299849302a30d9c4c8412f990e315c2ef859106fe1622094cf050e762722093c5730e1e0e541ce884b16d5042e641810b024e31fc5af81788217042c6418c7f15f22242093c1c5024e31fc46c84b4824f042c641802d008631fc31c8b93025e12c40938c7f025e00b4641815115f22e4c08580430b220e44094412793b61ae42c88aff024e1aec3c541518dc22652097cc7f0216321c2ce812f19061f7c63f412f93b6247c45b412b9596130a094c0390922124c5118802824f31fc48f86d70922124c42581090df623640aa410999062adc63f863909c61a3c34a83530211042e62b85df038a164448f8c8318fe2062084cc8318fe2e4c41d820e8117321c1bf808b08120eea016c02d18fa321402183f5054202e6069829a8137321c814820b03a50226069817b0bd901563f0875c805b321401682290b22010c3cb81c50bb6026a016cc7d190a11b40218c85005a022463086ed012231fc02a890b170a2a9c22781af190e0b540a84055990a0224021802d0f4631fc46c8c7d00ae071414e86ed0b2205c412785c90ba602e41ad812b00aa04a41e783370a62113c391808f03f2086a05ccc8518fa015c14c825f05da2ed463f87e111b2024463087a30212071414e86ed0b2207844f58aa7128602e41688245134d02e60858ac918fe321402b83e904720b6c05c8531024e2bfc2fb832b136a1c845c88265025d049e63f8a0f097e06bc0a7814b16ee1984126812683c3321463e80570b2232141f883d907c60d3c31183c082e3010c642822918fa015c016829904be16440e2809b02110546360862b0945049e31d895e821705340c68621096e2bfc3f9409b87e60f8c2be40918bb2026a044c02d0f46320a016cc85005a07140218c7d0532164402b808905da042c06780d302961d0a044c2ab190a00b40218c7d053208a42c8805701120c2404886e3019e242c2b68aa7089e321c16a8985024e1a82048c1e102110226642802d01120d6c021822905520d440b882290b2231f406780d30ada0242093c3d7121d02461f083ef0cfd02261558c85005a08a40218c7d0532164402b809106120c0c12580430dc60d9c044890b02a22a9c227824505a2049c4c2890e8497) (ReplayFast.packedGroup 6 0x9c2ec87d4804f2ac44c44025800e2ecc643801b008631f4012837f024a17645588988804b177c0aa838d071602e408f402380361644003804500461b842358c610fc21acc36680bb0af207bc2ec86288047008c0038045159e006c370894517662d7c4c48ab0804701143708007003616442ef8023154e29244fc857d0b61008e00d85df0086009c725801b1e8a2d7c50e90f3000e009400d8045159e1b84643846b0aea008c643837f05aa0f5c3db890f11da260a011d03d004620647ea4023a16e419c643820b205238dc1e98f05018a209c08180670d7a0b3c01186bf0bba009400d82d50b22022c00390cb0b8e041439b8444808b006c2c880071766011463087e10d6615e42ec8b2f009228ac4974049800e006c0228c610d662ecc2c887e10af217644c485c315f60094597824f031a009464382d50dda318412f804318fa0a6435988d9009218c4487808f089e04f44924045800e2ecc63e801b008601145af802d0bbe1aec4c48ab109ae1bac4c24045800e2ecc63e801b0086321c013837f024a17645588988805b164450e8589092612441cb8150804f321c2ef8299143a17d424982608037001c00d85a3004e001c4bc8c7e804f009c0168142804f001c013897918fd009e245801b000e168c00d86e1005a00940038c870b3a0b5463f89790a3e101c0a58c57138a1bbc3ce8971010a22c200dc00718fe006c24589788037001c00d8027008631fc0228024809b11fc2014045822e31f414c825f12f2178418780c30a5a14ec0e2898704f20e442d0895b0e11009e63f80250086001c00d825f12f2071464382d50b3a31f414c817d0bb227fc24589a904ee07b42aa81468037006c62b8007004e162c63f804318fa069c4bc402798ae006c63f804318fa001c013896f12f1009e4bc802711a5006e0218007004a31fc4bc8c7d190e0a642fa817d0a3e321c16a859d091607142ec862b13fe051c2908273003607b42d4852d04f20a1c318402d8fbe31fa013c6e30fb5009664180070086009c0168025008a0134029848918c214d421540538bb60714029868301b603744bd405399061bec0848c7f126213ca026c0270bb6321c0e28c7f004a0e1c2c88961000e320c5d98a08808b0094003897918fd00965af802d000e168c0124035a07a1e52012cc87004e04c457c800719062ecc0168c7f08d6315c44787dd004900b60038c830086009c63e802d008a16442ed81c518fe1f645c9817f02f605dc587880e805b00b40038bb315f231fc62b8988805b320c0038c7d0086009c4b7889718fd009e63f8035004e001c641802d0d762d7c026402d98fe00d401381c5000e321c0168bb313122bfc02d404d97662e4c5bb402d8bb200b201ac027190631fc2ef8819143900b61bf859a804f320c00382ef18fd001e0218007005a009c01a8c85038a05142c8854308320bac4be8b230bbe014c29c8470806b001c021802d09be31f2013c0270d22001a013c02d004e010c00389f5154e137c63e8804805b001c02181451906009c6428543005a164424281c508320bac348897d164616b42ef805313f203ac54d8385069207dc0c0805e805b00b43488006805b009c4fa8c830086001c62b899f132e00d40a28c8518fa015c2a18385025a28941474027800e009c4868c86804f001c0218c850a8600b4026805d06b6018464382d5004e10ec1c48875028a212c3f84027800e010c0a28c8500ba315c2a1802d009a0d6c64382d500fa1b841758b390a720d242518a9512ee009a03ec00700ba010c26f8c7c80c332141728303057d0176003805d121a321a02ecc7f0086001c016805d028a320c31c8b93190e321418b804d0a860bac1bd807d153a08ec1b486270c7e009e227802680bf017c63f405d9906010c642802d009a001c2a1805d05d6315c2a7834906d231fc02fcc83172625b202ecc7d190a315c641846d007600b40218007028a2ab4026854305d604b41a4882d00ba1704371810703ad00b6643802d05aa16740458007005a321c2ce848516ae3214273864d048900b66438007121a017c63f8043000e01f46418b930c722ab432f820d05ae321c1bd8c85000e00b418b8043028a167411d808500c20eec37d847504ae120203ecc850a86014c18e82f280bf00b46418c570dc222046438aad00863214302803b020e001c17581450b3a150c63f865f06a60b5c03986fb00c201f402c805306fa017a03ec80b01aa07c2030cc87038602143d5405f955a1b8462b8107040e0d4c58385f0806b087c63f402d805a321c00384850b3a2252016c043000e321c01a802d140a31f426f8c8318fe2e4c0e28145090a321463e8057190e16742a18aad08da197c4b682d70ac20b8450080610ade017c044406198fe2e4c63e8299090a321403085d501be03445a5817f169a01f4169408985be091203ec14f095901864cb88030f2100b6643800718fa010c6428091190a00b4022cc7f11b212d2016c15d090a069c069802d06cd00d6003848518fa010c2ef8c5718c2051414c80890eb500b61f6831880473c1475e816b1e1a0a7c094401b84fe0af2003c007005a1b7c63f88d90036321402180350152074487980231c6e0f4c78280c51d7a05ac0338f0d0216187c4138feb0576176c12f826704ba419c0e380b500fa2a9c78d89651faa13c479182e90802)))) (q (q (ReplayFast.packedGroup 6 0x1c424984910d6220342fe85491d7a393464380b91712302443e8367004e2de46298ac101861af4374903d11b6006423688e10bca06bc24290cb0c3a42dc55386550d32011c1d385c70f2a0eb40758feb051a1ab44a782d70216287c833859312c60e5c50684a30da6036419384a101b600c2075d03d11b6006c30f8c53216e03ac08a812280a7049c63e401998fe01f463e87d7176a00042cf812b123e2bfc5bf8b931faa3d1471b83d3025e01c424984910d6220342fe85491d7a393464380b91712302443e8367004e2de46298ac101861af437488e10bca121486590b7207a19548138c851fd20a34356894f142e042c50f905320ce164c46d8241072e014c76780470f6a1f0c3ca8963021a283449f86d3208a036453d83270032128456c80da804f1ee455388e118fa093428d802700a61fec41a8833052e241402c80290225045683384b9151e24ca000cc7f025e11ec6438aa70fae2ed40928129038a321c34c807d18fa006c553822b0fce1f943388c7f025e049409580010c3e1ee403880b911c21f5c32a8bb5204e3d1471b83d3083228748658aff0926124440c88b716fe1a6c1b38fd518a6018475e86b1101a17f42a4810b20ce045450e849109260d9c57f84190f7223843eb828d03ba287c4ba89df072e014c34f82f90f0204f4442887e822b3fac36181311c6e0f4c4068c7d08da393400d80c315c6081455e85b10142106c16e811482631af44f28a4d0262048a094c12900ce0a92098c05d024f04b4029412398fa0d9c00d861f216e40f47268f451c6e236c120879512c60434506893f0da6411406c8a7b064e1f0c25080db0972398c38e80470c763b3c096895e821711ec6438aa7024e048c0854125990e2a9c34c89f70ce208ac098400198fe11ec3dc807d18fa006c0388c8701722a9c47087d7176a1a64642812507860a9433887e50fce08ac03081310c7a135c00081dd16fe10141fe8a1f0f0204f443f84190c56079c4ba8885135e07141b389df072e014a09ec8e10f321ffc0d482468263238434c885902621e6444e887e825f01f463f8c7d0256074414985b10142277c1098395072e04ba098caa70dce0db428d412f83ca25ec0078a0282571f5c5da8af9056904a654386eb0829049e54781231221037643d86d301b203741b040df888a037a086d0b70219049656687828247077450f8adc822b2784180410d90f61b4c06c832701bb128406d80dd0ace432c3df407d976a321c03e85df0bb61b845538c7f00ce04344fb84d7131104366438aa70dc22a4a082c5d11a3e0bd203ec07d190e0454513862481eb432c0b081630ca6082485b80f480fb043486581d1104e409c6438f451c6e0f4c00d903d0b6231fc3eb88e10c8a3f5475e86b1101a17f42a4807d18fe0434370812480fb419c3708aa700e226e40828725216e1da43b382090246277c4938a9914922b443a08c851fd6392c30f80c30d861af44f28a4d01aa090436880d9064e128406d8a0d12c61e542d9807d0695048e6438af9024504960e88417072216c46438aa715ae048e4fa8c87180a23843eb8bb50d3224cc03384dd04561da43b385590f321ebc1788b91171206442e68b3f03ba076c4328314823f121420e411598ae1f2a086c6e10b5e07446438699021a31fc4708105154e26e43928485083a0e641c1822b0e7a1ce42688246821b315c57c8bb518fe2622085c0670479042631d8334820f150414a8b72820b238434341039d9e0ab207ac6d101e903ae4f28a4d0f2a0eb436880d9064e128406d8a0d076a41146308a7b1e8a0cea06fc0db094100ee0ac803a81bb43b430a40dba1d6185206cd0f30c05035e36286ca81ab177436540d196521b22062c6c50d91030e2fc861281770adc27240b9972207aa05ac2e9109102a62ef85db01fd026e47085e50c9205d40b987930e162c12011c9b7004615c204cc0d70dc61d62048c7770cdd022e643869905e2293c22a4089916a0c52042c86304d101f63c682f080e72c14033c62d0e9d018641e88410c8d010e354804280bf0b9c63e405d845a183c478883480af18e44708b930fae059a022c7450361006e0e2801a8077059442d803a80871a4c3b1876e805b321c20180448037006c62b802c8037006c0218c87190631fc01685df10322bda029c29910ea09aa024cc870d3216c4517404398fe23846418639155a009c34c862f008500b6641802d156e006c34c8c7f11c20f1431780438086320a022ca550ce1010e63f81410c722e4c51f403b8f72240c27a402d803600b40218c8318fe238401d816f112100ee641803b155a041c022402d805a1764643837f0b35011663f835300e5010e0218c830fbe31fa021c02d1422321a016cc8318fe2e4c3eb89d0804f1a3428540238dd61b9c2b2401b8036320c63f85d902f1006e0038c7f00e2276c63f87df1905001e63f81c5003616440118485000e16b448f8b230b0e1a042ef8c8713f22a9c54986eb0dce135a003c01b0b22008c2428007123e177c2ec8bbb1311009663086b28047006c513801b000e010c011802516be009c6308043000e006c2ef8591076200b463e402797662a9c28189890d7631f44228ab0804b006c0038bb3004a318435980271416321a013cab1131100960038bb3190e006c0128acf0dc2009c643801b0b22177c29b402786fe) (q (ReplayFast.packedGroup 6 0x206449789b6800f0f247258c7f216e419c81e902716be321c02181d10b6202540548feb0112321430f8f45009e23d42a682cd0d86001c42986bd092a035412089df124e015c7ea87c314f60f940244057990e206402b841d013502a63708aa7159e211c054892713bd034e149867a812b09f45af80890086030c6428bbb03a231f41498b990182321c41084770bbe1fbc03f8b79165e1aec069824909ad024678d80910129034e34c8aa70b6231f405081d10526084c060840f0392222c2cf8597115227cc375870d160a134c0d68420818716c40e88c7d14da02841498b99018211b4075820300ee10d4249807f00ea27840d584be80ef31f42d881d100be103c0754061872e1a72021c04318fd012686590b720ce41143d4896300920432021c04f00ee321c63e8b5f0086177c06f40438b620744027807718fa321c4ef8927120602e43eb8bb50f72030c32e80d3006e0e840d880610085014e833877306e2014a06fc7d701bd029e08c80a681cf268440d8293018211b40508a47003626ec08784e7108620ac291847881a72ed43eb8609134618f203bc07716be321c07385df176a034a07ac0a70489034e23d8b8b01a5039e060847d0525034e5538b05121501de5af807101a6321c14980c108da02844cc85b1063e338c2ef808916be013c3eb8bb501be017c59788790b22072403f8077043212fc4f084c881bf2ed40618b788093283449f86d520a2414c3e080d914d2037c02440d396be013c3eb8c87190a2eec0698b5f0fae32145dd8c87063e177c5bc8c8508f62bec07340d398fa240c3d987cd03e62b3c32880d30cd2061c4df81a1034a1fdc4f981e903ba262453a867480a7090402940e787862c1446840998b62074424e849f0a4e176463e809907920a4c53684ff01ce213a06ec56b03a9029e01f835b1165022604480f501ba321c4fa80a703fe320a07acb5f1906029c3b08c7e81d731f4060819d18f902266418089014e1d8463f40899906029c06e8c8701d6320c06e8c87014e02245b08c7c81d7122c0e885b10bb215dc55189df072a0e5c43188e5052631f43424097812e31f206ec8e7014e320c3b08c7e81af219444640d39206172a067c7d7176a041204dcaa30d321b8431c88e10456026a01dc03b16c231f2062ca3b14b9025e04b83eb0ead030e30489a309ad029e6318c5718fe320c40c8a1c813715642df409998fa030402f81cc812323d47678c7f1d7a195452e8a708117030437e8b4518f902264fa8aa080fb1fdc0cc407390c609ba036cc570ddd00e600085d90002122c01c8c87120100e60e2800113b627d4553848b0b221a8c01c8397072a218c3e88c571525001e4de885680030004003807118fd0026564800880cf1de43c2400180021bb46308ba7130a2ac202fc29300bd014e368896300a501764ec8193048d014e50680d901b61284024c32718c60d82000c0010b1e0744024805318c614da02dc38b08bd014e000804718fe1f5c5da8b78809331fc3eb8bb515f20ad2023caff15f2074402d403195f22752016c1370a8d00a624883950e35009e4b180dc803303144d880d68003000464380190bb6177c553802715fa2bec582890a804f006463f85df176a262200dcc7d01421a2454b82fe803307140008c8713d631fc038801911ba011c57d8052803300c40008c8713d62a9c00c8aff15fa2bec58280491531006603e8c7d052600c48338001190e27ac63f80b900e22a9c30d87d70caa2ed434c90271e8a006c71b8b7f17262e240138c850c3e3af43588019005200c46438001154e27ac03e8c7d0dc6033c0698a990ada0122014c0291cc639843bf877d005a2b2454c8705023a06e42d88a6c80a72b94242895118622ed400d840511360ecc16b84eb141d011e23d8aa7160a019c31e4029a16e3fac1e982cd0d863f542ad86bd13ca29343b98241190a3c6c7268c7d053e10943e18a7b06e2258c086893f0de22b1405086890205009e03e8c7d052600c463f8001190e27ac55387d7176a1a64331809b008e3d1471b83d3000201f463e8c8701321ac41668c7f0fae2ed45bf8b931faa156c35e86e912a61a64553809b004e3af401889eb037e314c1498271162e2b1c3318b89035e3c6c8338071216e02e430d88e10caa3934813801b0b761a5c60e8ac1053e10942e387730482014c30f806d07d200a402e8a7b026e0ab47678197042901762dd8c870c361a641b8896301ea047c5198a1a8053321c4f58aa718fa02842288203042e19d401482d702121c72029cc7d05263fa428e87c300b212bc0808a7b06e2258c086893f208a24ac3de4047808e028422a85b100ca047c185404787ca06ca018cc7f0002321c55389eb0032289a013c0a10b62029a00ccc87180a23843eb8bb50d3219c4115872701161f1c5c88b89004e31345f584030032321c34c8c05045619c422a813d0111009e57c8b78803318cc0b681750121000600085df18fe321c55387d7176a006400085db0bbe321c55386e713ee2a4a00ccb7915fa2bec03984d68003321c5538c7f0fae2ed4097847b000227dc0944001838a321c000859f025e1ee403e8c7f18fa04ac05c87d7176a247c57f849309222dfc1b38b8916f2314c00c80531d9e01748138c7f00fa31f400d87d7176a00042cf812b123e2bfc5bf8b931faa3d1471b83d3025e) (ReplayFast.packedGroup 6 0xe402580570b2207142ed8c7f10321f7c48f405794b6320a025c039009631f44098c851776032c2ed874908fa0a5c56786e106dd012e0258038809f0a5c462847c80971a8c1c885db063e16440e28961174d00ee01d814d097d011e4fa899e808b1e7c451823a803704fc00d40418382209201dc0ad015d00c619385df06c1001e55484431525001600285db000d006e09d8a30800f013c63f80070fae00145da80cf16da174414b80590819001e003800518fe296c64187df10322872003c1c518fe001c018804f18fe3214002800707fe31f43eb8bbb0eea157c641803b000a32140278c7f07fe31f45dd87d714fe032c3fc801b0a222c4201dcc871546122c22e86b9091a00ea018cc85009e00141c8803113be2b7c0208aff0d7101062d687b90fae2eec3ba8b7f16f2287c24b8a89151e253c12383930c7a193c52287fb106500c65dd87d715f20ad200dc3d50fbe320a003c1b7000a32141c885b1006232140208005072216c40318c7f159e00145138c85009e0f9c0028bbb008a1d444a4804700360a5c00340318062277a022c82f0bd231f402c84650e3101060028c8501962b5463e846501421db41d2401b8fa6155a003c00501962e72002c007000a2be45d38665000f001c0258065009e2ed4044800518ae2be463f87d70fe60f9c3ef809509da26245c48b91060e122c171801b180a27d440080c303a220144758a9f008a0e843fb8a91008204ec0c580d70e9a1d2c1ed4041860e1f5c3fe823d008205a43fd8337089200dc1ac835b06ae0a5c3dd82b30449011647385b103a2030c0148045001a004c063839700f6027c45588af0176023c02b82d70ce629a453381890361015e24581d10bb20e5c2c28307012a0a1430680a306ae0a24211404583a2122c18385d90052218c472898f052e06c412a80bb02920d043a1401b990e113416a858f06fe01aa003c00514020224025804f18fe1f7c5da8c5715f20f9c4c48307003630144008b9f10ce001c6128a010fae2ed457c8c571596264c4ae8157100a1c4c4a883a1142a290c3558044800f31f402f8006803701940028af918ae31fc0278bb51312122c044804b060e30943eb87f30fbe321c02b844d05aa27b42cc84310662064c12a89a106ba1f1c0d8805d12ba347c00d404b98fe1f5c0028c57190a2d9c4738c8700962d8463e406598fe00145da8af918ae136202bcc8709321764042838d0105013642180a6808f3214567865101661fdc02340098a3e0c1c1648009067a1832025cc85159e0f9c443807c808f32142338093030d006e396866e80130e5416482c2800f176463e83c9050603040e8827b0526116c23680a10b620acc20780991376043c109858301e203bc0998332800b011c003801b000a31fc004824900f22282023c00511cd006e00d800500ad006e63e8c85000e001400d80470e65006e002808106fe1764060808903a216c418988cf005609f432c40098df22ed4630874700cd001663f8bb5000e1fac630800509162cba002c00711aa013c5da87eb18c202a400480a9000e012c0028074801331f437c884d10be2df4186868b0c961fec4184005800e013c0e888d50096097c0488293190e27ac04e89a10fd602fc630800901722ed42d8846d014229b459e8a4700ca084c4e3824500b2006c00285d1107e2104026824710a219dc51e8b9a817f2ed43f580778b62028459e806503bd01d6149804f00e2024446a8bb518c207442d880a100ca01d437c884d0be622e203ac29304be11b405089990b6207445368b99134201dc122807507ee27842c884ba8153001c332409d98c21be44268acb10ba0d8c48a409b98c2224448d89188097001c642804b0bb21fb2025cc8718c2012a04ac4530a4a172404e409198c223dc42a872b0dfe1c04186400796be001c0448079089a2284023803d01220c2463f840b0bcd02461bf81d10b62277c2ef8047190a25cc63f408183b202fa02bcc7d06fe07443e4805f1141012e3eb8b6507861aec26b400796be001c0388c7e808703040694007800e31fa013c43501e9001e64380070c4a009c0218f45009e39340484027800e009c3128c86804f010c2d8800703a231f40608b99004e177c4ef8505072e0f741ca807f078e1c62013c0430b6231f414981d10142084c5cc87bb14da03047a28ebd0562013c5d482cd1d9e215c4298655000e2d7c64380c51e3629c42e786bf0fae186c85b90270112009c30f805f13422cf4101876107d2012c08d84351faa2a2c16e82d10b8e04d402b8feb0f8629ec0298bb521961214083815f082617240734057946a085c024c1af05c5009e18d8c84800f31fc0278f45190e010c2d88095000e009c2ef8049190a1f5c0e880911c9603045cc8293014229b423687bb0426266406e8471176a1d4a024c1d10151009e021827d1e8a013c1e48e4b0121001e13e8c7f204e02245af8c87008607442d880950152321430f8feb009e001c0248fd50f8629ec04086c30caa177c81e8f4520ce3b3c013903d204e0224643804303a216c404a80a9190a187c7f5804f000e01247ea87c314f6411405c9067127e2ed402b4027804e171c35e8281174a3af41584027a08a42dc06a87a90482009a02bcc8720a2414c5318a690f8e16cc52987d70b92174c2d880370f760d942088263031206c2024c5df0dc2))) (q (ReplayFast.packedGroup 6 0x52c293803700022ed40098c8500da31fc022803f1086029c63e832d00b203cc0374037806e1e9402440518002001413e8591038a12f2010c03f0f7207d401080ed0092210c0538a6f00dd012601b883510660a5c52c4047838a2dfc5be8aff0bbe0212022c005000209f40098c850b2207141aa835b097900f60098c85176a0004126806904fa07142c8804518fe01b401e80090096177c35d403d815a022457f803d06122dfc5c981af05c6011c1ad84bc808f16440e28001066e0cd425580fa808b012c0048c83008a177c35d4045815a206463f401398fe01142ef897315f6012c0048afd00ca31f43eb8012808b071463f87d70002021457f849309221ccc2938829123a31f4009c001176a011457f80130e660c7a022c0090096071404285df0d76071463f8bb5010a177c5bc83c309ad00ce02580238046320c63f848502f202b2011c00104fa00cc000804918fa010c2428c7f015a177c004802300d200cc2c884850b5a01f41cb806d18fe249c05685df0012128c40e86bb0296182c1fd87e910e5008e01183c300e61aec26b4023809231f40008033005201a42c884850b5a01f41cb8009015a177c4938385008e01040e282eb069e014405180450296182c07c80f709ce0cdc01184be8093164424285ad00fa002405685df154e2e82023c1c50ba6169c03d4041812a164411780a9131602aa019c1c50012321424280ad0bbe026449386bb103a135c039402181ca00ca00fcc8512e62bfc49786568027177c2878b2e801f3c6c2474009800200244088c82801331fc3b085df18fe00046438c61011a071413e80a50082016c1368009103212a4641800f005e185a004c5df0012321a007cc87011a09f402083ed0d49001e007802100aa3184009805f001e01240098c610b22122c497851f000e007c23782a7083e295c5a98c82800f001c63f80470096026a02fcc83091624bc35189b680ab321c2ca8055018616c419f85b706fe0fe202acc87011a16541c3843f00cd012638a8c7e808f147c24582d1141e038c2c8862b003e008415780bb061e111c05f88088027003c5dd87eb037a31840888569165e06bc2c8892f0026320c1688007019618ac090832f007a023a009cbbb0189003e0078047190e321400f802118c2004c0248013008e321c0de805513f216c42c8809280ab318402589b6809301246428c8306aa27e44f585b10dea126c05b84fd0c19012602f8c8518c2007c0108a930e0602ea009c00f190a31845da801318c2015463f40138fd601245be400f808e321c64281bd18c202745da800f057224ba007cc61190a011c643800f0026027a007cc61190a011c64381bd013a2ed43f58b2f008e321c6428c8318c206f404e800f176a16443f582d113c62da4315808e801f003c1848c83013f26dc213842f0f42027c353409d8c32144404e4013837a3184009800f01661864280809c816706f4630859109260a2c4db8ba7084e10b44b0409d8a2a07f2023cc6100423214023808d0b2a02740598c82813b02743f58c610f622742065cb7d13c62cbc55f40c58f622df2023c43f0e06242c0238a94818731845638adb0e5224a464387030b2a023403340bf990a2b1c63082fb12521a9205cc8290522031c16540b3804208da006c0130019011600280448117032c045404f8bbe013a020c005008102c60e28b988013002458840af80120ea2056c009143902ae00289568153001440a4087800a021a052c005114900e60028f0510c100c636880a501b602a40184005800a00e2054c0090941014e0048052814b002406c40a3801225f204ec00909b502660048ae6812700242bd409180122d7a047c00903910226004897a810b002435c40838012247a040c0090d0101f6004867e80f700242bf407984b2089c080402d94f600b43e184c1123a3faa01dc27d038a164401d8aed015501ce0368730801300240368c5715f22e32036c7d718fd019e03383bc808f11bc2da403381c207d2008c2c90c1900260048c7d038a176401c865b030a060c2d8848b0b19002601c85d9008e002424e849f0a4e0184431807300661b3a004c00900da321c03c85d9002a00441ca878680f301842ec808100e501b62ec890080131764480825f008e002406380c90bb20e543c34009818209f40e285d90011011e245804680c3031c03040478096320c2ec8901008e321a034c0050071017e64184430175002603e804b190e27d463e86fd00be176406480c70a02094c0e28033001209b40028591029607ea02fc06d1909002628f83070192031c2808253190e1764025851715660022019c293007201e464283070102321c2ca824304b6071400282350cfa11340468a3701620dfc02f8b9700d20efc1ad80fd00661c4409c852a80f30204121825b18fa2b3c37c8c870b2a00e40d182d9000a113404680a500f601e40e5803d00890206025811680fb09d447281830a4d01ee1ca82c680e709f403940798ed603f203ac29711ee2d8a035c65518fd019e07483aa80cb2b3c3fb80fe80c7000413e8b93100e2a8c4e885c50fc61f7415289e9019a31f414c847680bf321c2ca837f0779017613e84b2801b003400a879a80af321402b84e118fd015e5af807118fd012e63f804b0d46201c02587e1190600e42ed86a314b632141c8804b038a16444b0853e8097) (q (ReplayFast.packedGroup 5 0x2d9427d85df009e03240444007800a001c63f8c7d176a262457e8afb15621fdc4c24007800e00340008c6118fe01c485b8c830b22224c04383e90026001463e8bb500da04147828e4b11ea3d14007806b0bbe13c476782811e3618dc1cf800b05d23f54374861f009600cc86581bd001216c40418061015e000c57f84930946409c5ba8ebd0c1a171c52e84a5005a014a003c1bd000e177c00840078ec231fa002c00d0526071400287eb002a32145da80010b62028402184cb000e1be44618076800b00547f58c85001a004c00580011e8a001413e81c500960a4c78283c920ce00e42ef85c90ba6067c35e82e9080216c405085a508da010c1108a6d00f2132c100801d204e005c0388c7e802f42dc0118a8b2196006c4f28a4d01a2014c1208a7b00621f0c506800f12c6005c01a401b9faa1d8463f4017801228ec47a4015800200345da8009002a1ccc0128ab0802b09f4025829301820f2423b85df0b92174c3f78b65165e2bf457d892f139e31fc2638c830b22030414981c50b620284058821300fe08c4047802f005620dc20f87bc8027164400985df037a000400a8c610025005641480b90192005c248808e8027004c00a81bd0b2231fc004801f116e16c40404015802632140de8009000209f4148808b08ee31fc0bb817b116e164404740138012012c009806318fd004e0008c83064201842b6870f0ef500360e2800d190600440bc8c7e8023021440c8c7e801b000400880210026177c630800c8027000400d8011018e00840138c7f00263214190801500ea01b45da8ae9176a00f45bb87b9006e2bf44c440278022004c642812d003500865da800118fe00f413e81c50022031c00d819b00422ddc0368013190a1ee45bc8afd15f604b448180368043177c6308270802300040098c85003600440bb877a80230004010806d18fe004c642801b0642071401e8bb5008a3184403825f16ee06bc01483210ada001401d81c504fa0a6413b85d300820044305862b0cce0b440c78026805331f4014800118fe00f402288f70026321400d8321038a1ee401f8088808b004c642800100360c840368c7f038a00f43dc8bb500ba31f44818029011200fe000806d176a177c2e9817916ee01040d7803704a20046251801114d500de11e86db0ff900a657d8b790bbe0222010c07118fd006e63f8071000201b40098c8500420c240e2803d0f722ed402381af0052240c00d84d716f2177c04480608053001401d8c7d018211b405e80970e8618ac1688435048a01340244021800a0714000827d002632143dc8bb50b2200a40368c7f008a011c5c981af05c6014401f83370042) (ReplayFast.packedGroup 2 0x24403481bd000200440bc8c7e800300342788013000a392c47a82811e363c1431b839f000e3fa463e804b001232140a98f45001e2bac00085911126021c0808a2900ae42dc030903d0ca21f3400580b520ce00cc86581bd176a3f5463f806d0f860414397801900061e541208963141a00c48708b21165a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x880080004000000800020000000000800200080000008a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880080004000000800020000000000800200080000008a0100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880080004000000800020000000000800200080000008a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 87, 101, 115, 157, 175, 202, 219, 231, 235] 0x880080004000000800020000000000800200080000008a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
